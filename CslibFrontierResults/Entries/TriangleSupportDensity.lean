/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Convex.TriangleSupportDensity

register_result "triangle-support-dense-span" where
  title := "Uniform density of triangle support functions"
  topic := "convex geometry"
  sources := [
    { paper := OpenAI2026EuclideanSpectrum,
      theorem := "Lemma 5.4, Approximation by triangle support functions",
      locator := "openai/math 3344da5, build/ew.tex#L251-L255" }
  ]
  theorems := [
    Cslib.TriangleSupport.dense_span_continuousSupport
  ]
  review := .recorded
  reviewNote := "Independent Codex reviewer net8 compared the statement and definitions at \
    source digest 052b0eab2434 with the 24 November 2026 preprint at openai/math \
    3344da5. Pending upstream review."
  scope := "On the sphere of any finite-dimensional real inner product space, the linear \
    span of support functions of triangles is uniformly dense in the continuous \
    real functions. Ordered triples of vertices include segments and points."
