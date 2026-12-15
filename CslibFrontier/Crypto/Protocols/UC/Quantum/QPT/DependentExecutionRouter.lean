/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Static corruption routing on security-dependent ports

`DepRoute.Encoding` certifies the plain word conversions at the corruption router.
`DepQPTCertificate.routeCorrupt` uses them with the original handler certificate.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface

namespace DepRoute

variable {n : ℕ} {In Out NQ NR : ℕ → Type}

/-- Queries of the native protocol before corruption routing. -/
abbrev RawQuery (n : ℕ) (In NQ : ℕ → Type) (k : ℕ) := (Fin n × In k) ⊕ NQ k

/-- Queries of the native protocol after corruption routing. -/
abbrev RoutedQuery (n : ℕ) (In NQ : ℕ → Type) (k : ℕ) :=
  (Fin n × In k) ⊕ RoutedNetQ n (In k) (NQ k)

/-- The underlying native query, before testing whether the caller owns the party. -/
abbrev underlying {k : ℕ} : RoutedQuery n In NQ k → RawQuery n In NQ k
  | .inl party => .inl party
  | .inr (.inl party) => .inl party
  | .inr (.inr query) => .inr query

/-- The activation permitted by the static corruption set. -/
@[expose] def permitted {k : ℕ} (C : Finset (Fin n)) : RoutedQuery n In NQ k → Bool
  | .inl party => decide (party.1 ∉ C)
  | .inr (.inl party) => decide (party.1 ∈ C)
  | .inr (.inr _) => true

/-- Insert the reply tag required at the routed port. -/
abbrev routedReply {k : ℕ} (q : RoutedQuery n In NQ k) :
    protocolSpec n (In k) (Out k) (NQ k) (NR k) (underlying q) →
      protocolSpec n (In k) (Out k) (RoutedNetQ n (In k) (NQ k)) (RoutedNetR (Out k) (NR k)) q :=
  match q with
  | .inl _ => id
  | .inr (.inl _) => Sum.inl
  | .inr (.inr _) => Sum.inr

variable {iRaw : DepWordInterface (fun k => protocolSpec n (In k) (Out k) (NQ k) (NR k))}
  (iRouted : DepWordInterface (fun k => protocolSpec n (In k) (Out k)
    (RoutedNetQ n (In k) (NQ k)) (RoutedNetR (Out k) (NR k))))

/-- An activation parameter and its framed channel tag followed by the request word. -/
abbrev encRouteCall (n : ℕ) (Ch : Type) [Finite Ch] :
    (PPTParam n × (Ch × List Bool)) ↪ List Bool :=
  encProd (encPPTParam n) (encProd (encFinite Ch) encBits)

/-- Decode the request on the routed port. -/
abbrev decode (x : PPTParam n × (iRouted.Channel × List Bool)) : RoutedQuery n In NQ x.1.secParam :=
  let (ch, word) := x.2
  iRouted.decodeQuery x.1.secParam ch word

/-- Re-encode the underlying request in the protocol's word alphabet. -/
abbrev request (iRaw : DepWordInterface (fun k => protocolSpec n (In k) (Out k) (NQ k) (NR k)))
    (x : PPTParam n × (iRouted.Channel × List Bool)) : iRaw.Channel × List Bool :=
  let q := underlying (decode iRouted x)
  (iRaw.channel x.1.secParam q, iRaw.request x.1.secParam q)

/-- Translate a reply word under the native request into the routed reply representation. -/
abbrev reply (iRaw : DepWordInterface (fun k => protocolSpec n (In k) (Out k) (NQ k) (NR k)))
    (x : PPTParam n × (iRouted.Channel × List Bool)) (word : List Bool) : List Bool :=
  iRouted.reply x.1.secParam (decode iRouted x)
    (routedReply (decode iRouted x) (iRaw.decodeReply x.1.secParam
      (underlying (decode iRouted x)) word))

/-- Encode the refusal. Native network queries are always permitted. -/
abbrev refuse (x : PPTParam n × (iRouted.Channel × List Bool)) : List Bool :=
  match decode iRouted x with
  | .inl q => iRouted.reply x.1.secParam (.inl q) none
  | .inr (.inl q) => iRouted.reply x.1.secParam (.inr (.inl q)) (.inl none)
  | .inr (.inr _) => []

/-- Uniform strict-PPT word operations of static corruption routing. They depend only on the
ports and the corruption test and apply to any protocol with those presentations. -/
structure Encoding
    (iRaw : DepWordInterface (fun k => protocolSpec n (In k) (Out k) (NQ k) (NR k))) : Prop where
  /-- Translate the routed request into the raw activation's encoding. -/
  request_ppt : ComputableInPolyTime (request iRouted iRaw) (encRouteCall n iRouted.Channel)
    (encProd (encFinite iRaw.Channel) encBits)
  /-- Decide whether the routed activation is permitted. -/
  permitted_ppt : ComputableInPolyTime (fun x => permitted x.1.corrupted (decode iRouted x))
    (encRouteCall n iRouted.Channel) encBool
  /-- Encode the activation's reply for the routed caller. -/
  reply_ppt : ComputableInPolyTime (fun x => reply iRouted iRaw x.1 x.2)
    (encProd (encRouteCall n iRouted.Channel) encBits) encBits
  /-- Encode the refusal for the routed caller. -/
  refuse_ppt : ComputableInPolyTime (refuse iRouted) (encRouteCall n iRouted.Channel) encBits

variable {O ιI : ℕ → Type} {LI I : (k : ℕ) → ιI k → Type}
  {LP : (k : ℕ) → Fin n × In k → Type} {LN : (k : ℕ) → NQ k → Type}
  {M : (k : ℕ) → Finset (Fin n) → QMachine (O k) (LI k) (I k) (Sum.elim (LP k) (LN k))
    (protocolSpec n (In k) (Out k) (NQ k) (NR k))}
  {iI : DepWordInterface I}
  {cI : ∀ k, ιI k → ℕ} {lI : ∀ k q, LI k q ≃ Fin (cI k q)}
  {cP : ∀ k, Fin n × In k → ℕ} {lP : ∀ k q, LP k q ≃ Fin (cP k q)}
  {cN : ∀ k, NQ k → ℕ} {lN : ∀ k q, LN k q ≃ Fin (cN k q)}

private abbrev routed (M : (k : ℕ) → Finset (Fin n) →
    QMachine (O k) (LI k) (I k) (Sum.elim (LP k) (LN k))
      (protocolSpec n (In k) (Out k) (NQ k) (NR k))) :=
  fun k C => (M k C).routeCorrupt C

private abbrev routeWord (cert : DepQPTCertificate M iI iRaw lI (lendSum lP lN))
    (p : PPTParam n) (req : iRouted.Channel × List Bool) (state : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ iI.Channel) (List Bool × List Bool) :=
  if permitted p.corrupted (decode iRouted (p, req)) then
    (fun out => (reply iRouted iRaw (p, req) out.1, out.2)) <$>
      qWordHandleDep M iI iRaw lI (lendSum lP lN) cert.own cert.codec p
        (request iRouted iRaw (p, req)) state
  else
    pure (refuse iRouted (p, req),
      (cert.codec p.secParam p.corrupted).enc ((cert.codec p.secParam p.corrupted).decode state))

private theorem routeWord_eq (cert : DepQPTCertificate M iI iRaw lI (lendSum lP lN))
    (p : PPTParam n) (req : iRouted.Channel × List Bool) (state : List Bool) :
    qWordHandleDep (routed M) iI iRouted lI (lendSum lP (lendSum lP lN))
      cert.own cert.codec p req state = routeWord iRouted cert p req state := by
  unfold routeWord qWordHandleDep qWordHandle
  -- Keep the decoded query let-bound while rewriting the canonical request.
  dsimp -zeta only [request, reply, refuse]
  rw [iRaw.decodeQuery_request,
    show iRouted.decodeQuery p.secParam req.1 req.2 = decode iRouted (p, req) from rfl]
  generalize decode iRouted (p, req) = q
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · by_cases hi : i ∈ p.corrupted
    · simp only [routed, Sum.elim_inl, hi, QMachine.routeCorrupt_handle_inl_of_mem,
        permitted, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      erw [StateT.run_pure, qLowerWith_pure, map_pure]
      rfl
    · simp only [routed, Sum.elim_inl, lendSum, hi, not_false_eq_true,
        QMachine.routeCorrupt_handle_inl_of_notMem, permitted, decide_true, ↓reduceIte,
        underlying, id_eq, Functor.map_map, iRaw.decodeReply_reply]
      rfl
  · by_cases hi : i ∈ p.corrupted
    · simp only [routed, Sum.elim_inr, Sum.elim_inl, lendSum, hi,
        QMachine.routeCorrupt_handle_inr_inl_of_mem, permitted, decide_true, ↓reduceIte,
        routedReply, underlying, Functor.map_map, iRaw.decodeReply_reply]
      erw [StateT.run_map (m := ProbOracleComp _), qLowerWith_map, Functor.map_map]
      rfl
    · simp only [routed, Sum.elim_inr, Sum.elim_inl, hi, not_false_eq_true,
        QMachine.routeCorrupt_handle_inr_inl_of_notMem, permitted, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      erw [StateT.run_pure, qLowerWith_pure, map_pure]
      rfl
  · simp only [routed, Sum.elim_inr, lendSum,
      QMachine.routeCorrupt_handle_inr_inr, permitted, ↓reduceIte, routedReply, underlying,
      Functor.map_map, iRaw.decodeReply_reply]
    erw [StateT.run_map (m := ProbOracleComp _), qLowerWith_map, Functor.map_map]
    rfl

private abbrev HandlerCall (n : ℕ) (Ch : Type) := PPTParam n × (Ch × List Bool) × List Bool

private abbrev encRouteHandler (n : ℕ) (Ch : Type) [Finite Ch] :=
  encHandlerCall (encPPTParam n) (encFinite Ch) encBits

private theorem routeWord_ppt (cert : DepQPTCertificate M iI iRaw lI (lendSum lP lN))
    (encoding : Encoding iRouted iRaw) :
    IsOraclePPTOn (encRouteHandler n iRouted.Channel) (encProd encBits encBits)
      (fun x : HandlerCall n iRouted.Channel => routeWord iRouted cert x.1 x.2.1 x.2.2) := by
  let call := encRouteHandler n iRouted.Channel
  have hparams : ComputableInPolyTime (fun x : HandlerCall n iRouted.Channel => (x.1, x.2.1))
      call (encRouteCall n iRouted.Channel) := by
    unfold call encRouteHandler encHandlerCall encRouteCall
    realize_ppt
  have hprepare : ComputableInPolyTime
      (fun x : HandlerCall n iRouted.Channel => (x.1, request iRouted iRaw (x.1, x.2.1), x.2.2))
      call (encRouteHandler n iRaw.Channel) := by
    have hrequest := encoding.request_ppt.comp hparams
    unfold call encRouteHandler encHandlerCall at *
    realize_ppt
  have hpost : ComputableInPolyTime
      (fun x : HandlerCall n iRouted.Channel × (List Bool × List Bool) =>
        (reply iRouted iRaw (x.1.1, x.1.2.1) x.2.1, x.2.2))
      (encProd call (encProd encBits encBits)) (encProd encBits encBits) := by
    have hreply := encoding.reply_ppt
    unfold call encRouteHandler encHandlerCall encRouteCall at *
    realize_ppt
  have hno : IsOraclePPTOn (Operation := DeviceOperation ⊕ iI.Channel)
      call (encProd encBits encBits)
      (fun x : HandlerCall n iRouted.Channel => pure (refuse iRouted (x.1, x.2.1),
        (cert.codec x.1.secParam x.1.corrupted).enc
          ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))) := by
    have hnormalize := cert.normalize
    have hrefuse := encoding.refuse_ppt.comp hparams
    unfold call encRouteHandler encHandlerCall at *
    realize_ppt
  exact IsOraclePPTOn.cond (encoding.permitted_ppt.comp hparams)
    ((cert.handle.preprocess hprepare).map_with hpost) hno

private theorem route_lendCard (cert : DepQPTCertificate M iI iRaw lI (lendSum lP lN))
    (encoding : Encoding iRouted iRaw) :
    ComputableInPolyTime
      (fun x : PPTParam n × (iRouted.Channel × List Bool) =>
        Sum.elim (cP x.1.secParam) (Sum.elim (cP x.1.secParam) (cN x.1.secParam))
          (decode iRouted x))
      (encRouteCall n iRouted.Channel) encUnary := by
  have hprep : ComputableInPolyTime
      (fun x : PPTParam n × (iRouted.Channel × List Bool) => (x.1, request iRouted iRaw x))
      (encRouteCall n iRouted.Channel) (encRouteCall n iRaw.Channel) := by
    have hrequest := encoding.request_ppt
    unfold encRouteCall at *
    realize_ppt
  convert cert.lendCard.comp hprep using 1
  funext x
  simp only [Function.comp_apply, request, iRaw.decodeQuery_request, decode]
  generalize iRouted.decodeQuery x.1.secParam x.2.1 x.2.2 = q
  rcases q with q | q | q <;> rfl

private theorem route_growth (cert : DepQPTCertificate M iI iRaw lI (lendSum lP lN))
    (encoding : Encoding iRouted iRaw) :
    ∃ g : PPTParam n → List Bool → ℕ,
      PolyBounded (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
        (fun x => g x.1 x.2) ∧
      ∀ p req, cert.growth p (request iRouted iRaw (p, req)).2 ≤ g p req.2 := by
  let encGrowth := encProd (encPPTParam n) encBits
  have hprep : ComputableInPolyTime
      (fun x : PPTParam n × (iRouted.Channel × List Bool) => (x.1, (request iRouted iRaw x).2))
      (encRouteCall n iRouted.Channel) encGrowth := by
    have hrequest := encoding.request_ppt
    unfold encRouteCall encGrowth at *
    realize_ppt
  obtain ⟨c, d, hle⟩ := (cert.growth_poly.comp hprep.polyBounded_length).exists_le
  let bound (len : ℕ) := c * (len + (2 * Nat.card iRouted.Channel + 2))^d
  refine ⟨fun p w => bound (encGrowth (p, w)).length, ?_, fun p req => ?_⟩
  · exact PolyBounded.of_polynomiallyBounded _ (by unfold bound; fun_prop)
  refine (hle (p, req)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  have htag := length_encFinite_lt req.1
  unfold encRouteCall encGrowth
  enc_len

private theorem route_elementary (cert : DepQPTCertificate M iI iRaw lI (lendSum lP lN))
    (k : ℕ) (C : Finset (Fin n)) (q : RoutedQuery n In NQ k) (s : (M k C).State) :
    OracleComp.QueriesSatisfy IsElementaryReq ((((M k C).routeCorrupt C).handle q).run s) := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · rw [QMachine.routeCorrupt_handle_inl_of_mem _ _ hi]
      exact OracleComp.QueriesSatisfy.pure _
    · rw [QMachine.routeCorrupt_handle_inl_of_notMem _ _ hi]
      exact cert.elementary k C (.inl (i, x)) s
  · by_cases hi : i ∈ C
    · rw [QMachine.routeCorrupt_handle_inr_inl_of_mem _ _ hi]
      erw [StateT.run_map (m := ProbOracleComp _), OracleComp.queriesSatisfy_map_iff]
      exact cert.elementary k C (.inl (i, x)) s
    · rw [QMachine.routeCorrupt_handle_inr_inl_of_notMem _ _ hi]
      exact OracleComp.QueriesSatisfy.pure _
  · rw [QMachine.routeCorrupt_handle_inr_inr]
    erw [StateT.run_map (m := ProbOracleComp _), OracleComp.queriesSatisfy_map_iff]
    exact cert.elementary k C (.inr q) s

/-- Static corruption routing preserves a machine's uniform strict-QPT certificate under efficient
word operations for routing. Both caller views of a party activation use the same lending order. -/
def _root_.Cslib.Crypto.Protocols.UC.Quantum.DepQPTCertificate.routeCorrupt
    (cert : DepQPTCertificate M iI iRaw lI (lendSum lP lN))
    (encoding : Encoding iRouted iRaw) :
    DepQPTCertificate (fun k C => (M k C).routeCorrupt C) iI iRouted lI
      (lendSum lP (lendSum lP lN)) :=
  let g := Classical.choose (route_growth iRouted cert encoding)
  have hg := Classical.choose_spec (route_growth iRouted cert encoding)
  { codec := cert.codec
    own := cert.own
    init := cert.init
    handle := (routeWord_ppt iRouted cert encoding).of_eq fun x =>
      (routeWord_eq iRouted cert x.1 x.2.1 x.2.2).symm
    normalize := cert.normalize
    lendCard := route_lendCard iRouted cert encoding
    growth := g
    growth_poly := hg.1
    preserve := by
      intro p req s y hy
      change (M p.secParam p.corrupted).State at s
      rw [routeWord_eq iRouted cert] at hy
      change y ∈ OracleComp.support (routeWord iRouted cert p req _) at hy
      simp only [routeWord] at hy
      split at hy
      · obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
        exact (cert.preserve p (request iRouted iRaw (p, req)) s r hr).trans
          (Nat.add_le_add_left (hg.2 p req) _)
      · erw [(cert.codec p.secParam p.corrupted).decode_enc] at hy
        erw [OracleComp.eq_of_mem_supportWith_pure hy]
        exact Nat.le_add_right _ _
    elementary := route_elementary cert }

end DepRoute

end Cslib.Crypto.Protocols.UC.Quantum
end
