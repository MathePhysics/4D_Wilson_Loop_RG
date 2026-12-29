module

public import CoreLean.BlockHolonomiesII
public import CoreLean.Hessian
public import CoreLean.SequenceOperators
public import CoreLean.SupportContinuation
public import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# Upstream's local predicates along an equality of sizes

Additions to upstream's lattice predicates: the transport of sites and configurations along an
equality of sizes (`CoreLean.Site.cast`, `CoreLean.Config.cast`, `Lattice/ConfigCast.lean`) is
compatible with upstream's predicates on sets of sites and with the current.  They identify the
supports of our lattices with those of upstream's fine lattice `Site (N₀ S)`
(`CoreLean.WilsonLoop.SupportField.toSupported`, `Core/SupportedConfigBridge.lean`).  They are
kept apart from `Lattice/ConfigCast.lean` to keep its imports narrow, and use nothing of our
folder but that file, so that they can be offered upstream as they are.

## Main statements

* `CoreLean.LatticePaths.plaqIn_image_cast`, `CoreLean.SupportCont.six_plaqIn_image_cast`,
  `CoreLean.SequenceOperators.cast_mem_bondsOf_image_cast`: the plaquettes with corners in a set,
  the six plaquettes of a bond and the bonds of a set are transported with the set.
* `CoreLean.BlockHolonomies.plaqBoundHS_cast_iff`: the plaquette bounds `PlaqBoundHS` are
  transported with the configuration and the set.
* `CoreLean.current_cast`, `CoreLean.Form1.cast_current`: the current of a transported
  configuration at a transported bond, and as a form.
* `CoreLean.Site.cast_ofs`, `CoreLean.RelativeAverage.trans_cast`: the shift by offsets and the
  mean transports commute with the transport.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

variable {N n n' : ℕ}

section Cast

variable (h : n = n') {A : Set (Site n)}

/-- A plaquette has its corners in the transport of a set of sites if and only if the plaquette
of the site transported back has its corners in the set. -/
@[simp]
theorem LatticePaths.plaqIn_image_cast {μ ν : Fin 4} {x : Site n} :
    LatticePaths.PlaqIn (Site.cast h '' A) μ ν (x.cast h) ↔ LatticePaths.PlaqIn A μ ν x := by
  simp only [LatticePaths.PlaqIn, ← Site.cast_unit h, ← Site.cast_add, Site.cast_mem_image_cast]

/-- The six plaquettes of a bond have their corners in the transport of a set of sites if and only
if those of the bond transported back have their corners in the set. -/
@[simp]
theorem SupportCont.six_plaqIn_image_cast [NeZero n] [NeZero n'] {μ : Fin 4} {x : Site n} :
    SupportCont.Six (LatticePaths.PlaqIn (Site.cast h '' A)) μ (x.cast h) ↔
      SupportCont.Six (LatticePaths.PlaqIn A) μ x := by
  simp only [SupportCont.Six, ← Site.cast_unit h, ← Site.cast_sub, LatticePaths.plaqIn_image_cast]

/-- A bond has both ends in the transport of a set of sites if and only if the bond transported
back has both ends in the set. -/
@[simp]
theorem SequenceOperators.cast_mem_bondsOf_image_cast {μ : Fin 4} {x : Site n} :
    x.cast h ∈ SequenceOperators.bondsOf (Site.cast h '' A) μ ↔
      x ∈ SequenceOperators.bondsOf A μ := by
  simp only [SequenceOperators.bondsOf, Set.mem_ofPred_eq, ← Site.cast_unit h, ← Site.cast_add,
    Site.cast_mem_image_cast]

/-- The plaquette bounds of a transported configuration on the transport of a set of sites are the
plaquette bounds of the configuration on the set. -/
theorem BlockHolonomies.plaqBoundHS_cast_iff [NeZero n] [NeZero n'] {U : Config N n} {c : ℝ} :
    BlockHolonomies.PlaqBoundHS (U.cast h) (Site.cast h '' A) c ↔
      BlockHolonomies.PlaqBoundHS U A c := by
  simp only [BlockHolonomies.PlaqBoundHS]
  refine forall_congr' fun μ ↦ forall_congr' fun ν ↦ ?_
  rw [Site.forall_cast h]
  simp only [LatticePaths.plaqIn_image_cast, plaq_cast]

/-- The current of a transported configuration at the transported bond is the current of the
configuration at the bond. -/
@[simp]
theorem current_cast [NeZero n] [NeZero n'] {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput)
    (U : Config N n) (μ : Fin 4) (x : Site n) :
    current a hG (U.cast h) μ (x.cast h) = current a hG U μ x := by
  subst h
  rfl

/-- The current of a transported configuration is the transported current. -/
@[simp]
theorem Form1.cast_current [NeZero n] [NeZero n'] {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput)
    (U : Config N n) : Form1.cast h (current a hG U) = current a hG (U.cast h) := by
  subst h
  rfl

/-- The transport of sites commutes with the shift by integer offsets
(`CoreLean.LatticePaths.ofs`). -/
theorem Site.cast_ofs [NeZero n] [NeZero n'] (y : Site n) (m : Fin 4 → ℤ) :
    (LatticePaths.ofs y m).cast h = LatticePaths.ofs (y.cast h) m := by
  subst h
  rfl

/-- **The mean transports do not see the transport of the lattice**: upstream's
`CoreLean.RelativeAverage.trans` of a configuration and a centre transported along an equality of
sizes is that of the configuration and the centre. -/
theorem RelativeAverage.trans_cast [NeZero n] [NeZero n'] (V : Config N n) (y : Site n) (r : ℕ)
    (x : BlockPaths.Pts r) : RelativeAverage.trans (V.cast h) (y.cast h) r x =
      RelativeAverage.trans V y r x := by
  subst h
  rfl

end Cast

end CoreLean
