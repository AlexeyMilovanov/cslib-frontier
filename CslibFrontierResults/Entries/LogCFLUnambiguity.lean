/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.LogCFL.Unambiguous

/-! # Unambiguous auxiliary pushdown automata for LogCFL -/

register_result "logcfl-unambiguous-auxiliary-pushdown" where
  title := "LogCFL equals unambiguous auxiliary pushdown polynomial time, closed under complement"
  topic := "space complexity"
  sources := [
    { paper := PavanVinodchandran2026,
      theorem := "Section 2, Theorem (unnumbered: LogCFL = UAuxPDA(O(log n), poly(n)))",
      locator := "ECCC TR26-340, §2, pp. 1–3; arXiv:2611.30892v1 (23 Nov 2026, SHA-256 \
        e2372668), §2, printed and PDF p. 1 (proof pp. 1–3)" }
  ]
  theorems := [Cslib.Complexity.LogCFL_eq_UAuxPDA]
  corollaries := [Cslib.Complexity.coUAuxPDA_eq_UAuxPDA, Cslib.Complexity.compl_mem_LogCFL_iff]
  review := .agentReviewed
  reviewNote := "Independent automated agent primary-source and statement checks (not human \
    review; 0 human reviews): ECCC TR26-340 §2, pp. 1–3 was checked against the same \
    LogCFL/UAuxPDA/coUAuxPDA/AuxPDA/CountingAuxPDA definitions in \
    https://github.com/cslib-community/cslib-frontier/pull/9646#pullrequestreview-6133024337 \
    (at febc3ed24d), and a standalone six-point delta check by src-check-15893 on 2026-12-13 at \
    main commit 827ecc7556 (recorded on \
    https://github.com/cslib-community/cslib-frontier/pull/15893) verified LogCFL_eq_UAuxPDA, \
    coUAuxPDA_eq_UAuxPDA, compl_mem_LogCFL_iff, and all opened definitions against \
    PavanVinodchandran2026 arXiv:2611.30892v1 (23 Nov 2026, https://arxiv.org/pdf/2611.30892v1, \
    3 pp., SHA-256 e2372668, §2 Theorem p. 1, proof pp. 1–3). The ECCC TR26-340 PDF was not \
    re-downloaded in the delta pass, and paywalled Sudborough1978 and \
    BorodinCookDymondRuzzoTompa1989 were not inspected directly and are credited in scope \
    rather than sources."
  scope := "For every type α and injective binary encoding enc : α ↪ List Bool, \
    LogCFL_eq_UAuxPDA proves LogCFL enc = UAuxPDA enc unconditionally. LogCFL uses Sudborough's \
    logarithmic-workspace, polynomial-time AuxPDA characterization (Sudborough1978), charging \
    visited work cells across all computation prefixes while leaving the stack uncharged, with \
    an all-branches polynomial clock; UAuxPDA counts accepting occurrence traces of a single \
    CountingAuxPDA with a polynomial total, underflow-free all-branches halting clock \
    (acceptCount ∈ {0, 1}). On bitstrings (encBits), equivalence with logspace-uniform SAC¹ is \
    proved separately in VenkateswaranSAC1.LogCFL_eq_LogspaceUniformSAC_one, while equivalence \
    with logspace reducibility to context-free languages remains tracked in #7920. The \
    companion complement-closure corollaries coUAuxPDA_eq_UAuxPDA and compl_mem_LogCFL_iff go \
    beyond the named PavanVinodchandran2026 §2 statement (with LogCFL = coLogCFL classically \
    due to BorodinCookDymondRuzzoTompa1989)."
