/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Lieb.Frozen.YoungSymmetrizer
public import Lieb.Frozen.SpechtChar
public import Lieb.Frozen.NormImmanant
public import Lieb.Frozen.DurfeeRank
public import Lieb.Frozen.DominanceEventually
public import Lieb.Frozen.DominanceLargeOrder
public import Lieb.Frozen.DominanceBoundedDurfee
public import Lieb.Frozen.DominanceSmallOrder
public import Lieb.Basic.ImmanantAPI
public import Lieb.Permanent.BlockPermanent
public import Lieb.Permanent.CauchyInterlacing
public import Lieb.Permanent.ComplexWick
public import Lieb.Permanent.ContinuousGoodSet
public import Lieb.Derangement.ElementaryFS
public import Lieb.Derangement.DerangementAndSpike
public import Lieb.Derangement.DerangementBound
public import Lieb.Derangement.SpikeBound
public import Lieb.Derangement.SharpDerangement
public import Lieb.Spike.SharpNaruseSpike
public import Lieb.Spike.SharpNaruseSpike0431
public import Lieb.Rep.SchurPoly
public import Lieb.Rep.Bialternant
public import Lieb.Rep.YoungSymmetrizerThm
public import Lieb.Rep.SchurWeyl
public import Lieb.Rep.Naruse
public import Lieb.Rep.NaruseProof
public import Lieb.BoundedBox.PieriWidthDrop
public import Lieb.BoundedBox.TwoRowAndPieriCone
public import Lieb.BoundedBox.WidthDropTwenty
public import Lieb.BoundedBox.WidthDropTwentyFinal
public import Lieb.BoundedBox.WeakPeeling
public import Lieb.BoundedBox.SharpWidthDrop
public import Lieb.PermCap.SraNormalizedSchur
public import Lieb.PermCap.SraTheorem
public import Lieb.PermCap.FlagAndSquarefree
public import Lieb.PermCap.FlagIntegral
public import Lieb.PermCap.SquarefreeFraction
public import Lieb.PermCap.PermanentCap
public import Lieb.PermCap.SharpPermanentCap
public import Lieb.Assembly.HeavyLightSplit
public import Lieb.Assembly.QualAssembly
public import Lieb.Assembly.CertifiedEngine
public import Lieb.Assembly.CertifiedEngine0431
public import Lieb.Assembly.ExplicitDominance
public import Lieb.Durfee.PurePeeling
public import Lieb.Durfee.HeightDropSeven
public import Lieb.Durfee.BoundedDurfee
public import Lieb.Durfee.TableauExitSoundness
public import Lieb.Durfee.ProductInputSoundness
public import Lieb.Durfee.CertificateReduction

/-!
# Lieb's permanental dominance conjecture at large orders

Root library for the Lean 4 formalization of ordinary Lieb permanental dominance for complex
positive semidefinite matrices of sufficiently large order. Public definitions and headline theorem statements live in `Lieb/Frozen/`; this root imports
the complete proved library, including the large-order, bounded-Durfee-rank, small-order, and
certificate-soundness theorems.
-/
