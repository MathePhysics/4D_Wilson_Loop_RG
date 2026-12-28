module

public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.Normalisation
public import CoreLean.WilsonLoop.Proof.ObservableCast

/-!
# Loop ensembles along an equality of sizes

The ensembles of [WL] `thm:main` are given on the lattice `𝕋_q` with `2 L^{m_T + q}` sites per side.
On the torus of a run this is the lattice of the order `K - q`, whose number of sites per side is
equal to that number, but not by definition.  This file transports an ensemble along the equality
and records that the notions of [WL] do not change.

## Main definitions

* `Ensemble.cast`: the ensemble along `n = n'`.

## References

* [WL] `def:loop-ensemble`, `eq:ensemble-observable`, `eq:dressed-loop`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.Ensemble

variable {N : ℕ} {G : GaugeGroup N} {n n' : ℕ}

/-- An ensemble of the lattice with `n` sites per side as an ensemble of the lattice with `n' = n`
sites per side. -/
def cast (h : n = n') (E : Ensemble n G) : Ensemble n' G := h ▸ E

variable (h : n = n') (E : Ensemble n G)

@[simp]
theorem cast_rfl : E.cast rfl = E := rfl

@[simp]
theorem cast_cast {n'' : ℕ} (h' : n' = n'') : (E.cast h).cast h' = E.cast (h.trans h') := by
  subst h h'
  rfl

@[simp]
theorem repConst_cast : (E.cast h).repConst = E.repConst := by
  subst h
  rfl

@[simp]
theorem perimeterSum_cast : (E.cast h).perimeterSum = E.perimeterSum := by
  subst h
  rfl

@[simp]
theorem admissible_cast {Λ : ℝ} : (E.cast h).Admissible Λ ↔ E.Admissible Λ := by
  subst h
  rfl

@[simp]
theorem smallDiameter_cast : (E.cast h).SmallDiameter ↔ E.SmallDiameter := by
  subst h
  rfl

/-- The observable on a finer lattice does not change. -/
theorem castObservable_cast {m r : ℕ} (h' : m = r * n') :
    (E.cast h).castObservable r h' = E.castObservable r (h'.trans (congrArg _ h.symm)) := by
  subst h
  rfl

/-- The normalisation of the ensemble at the step `K - j_q` is the product of the normalisations
of its loops ([WL] `eq:dressed-loop`). -/
theorem ensembleStepFactor_stop_cast {L : ℕ} (rg : RGConstruction G L) (K q : ℕ) (gbar : ℝ) :
    rg.ensembleStepFactor K q gbar (E.cast h) (K - rg.stoppingIndex gbar q) =
      (E.loops.map fun p ↦ rg.normalisation K q gbar p.1 p.2).prod := by
  subst h
  exact rg.ensembleStepFactor_stop K q gbar E

/-- A sum over the loops of a function of `c_π` and of the perimeter does not change. -/
theorem sum_loops_cast (f : ℝ → ℕ → ℝ) :
    ((E.cast h).loops.map fun p ↦ f p.2.repConst p.1.perimeter).sum =
      (E.loops.map fun p ↦ f p.2.repConst p.1.perimeter).sum := by
  subst h
  rfl

/-- A property of the perimeters of the loops does not change. -/
theorem forall_perimeter_cast (p : ℕ → Prop) :
    (∀ c ∈ (E.cast h).loops, p c.1.perimeter) ↔ ∀ c ∈ E.loops, p c.1.perimeter := by
  subst h
  rfl

/-- The product of the normalisations of the loops is not zero (`normalisation_ne_zero`). -/
theorem prod_normalisation_ne_zero {L : ℕ} (rg : RGConstruction G L) (K q : ℕ) (gbar : ℝ) :
    (E.loops.map fun p ↦ rg.normalisation K q gbar p.1 p.2).prod ≠ 0 :=
  List.prod_ne_zero fun h ↦
    let ⟨p, _, hp⟩ := List.mem_map.1 h
    rg.normalisation_ne_zero K q gbar p.1 p.2 hp

end CoreLean.WilsonLoop.Ensemble
