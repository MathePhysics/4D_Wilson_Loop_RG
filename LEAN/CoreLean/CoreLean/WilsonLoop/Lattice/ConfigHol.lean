module

public import CoreLean.WilsonLoop.Lattice.GField
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic

/-!
# Parallel transport of configurations — continuity in a parameter, paths near the identity

Three facts about the parallel transport `U(γ) = U(b_1) ⋯ U(b_n)` (`CoreLean.Config.hol`) of a
configuration with values in `GL(N, ℂ)`, used by the averages of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`, `lem:unit-average-bond`):

* along a family of configurations whose values on the positive bonds are continuous at a point,
  the transports are continuous there (the values on the negative bonds are inverses);
* a path whose bonds carry values within `t` of `1` (with their inverses, for the bonds run
  backwards) carries a transport within `(1 + t)^{|γ|} - 1` of `1`, hence within
  `e^{|γ| a} - 1` if `t = e^a - 1`; this is the bound "by multiplying out" of the proof of
  `lem:unit-average-bond`;
* two configurations whose values along a path have norm at most `1` (as unitary values do) and
  lie within `t` of each other carry transports within `|γ| t` of each other.

## Main statements

* `CoreLean.Config.coe_hol`, `CoreLean.Config.hol_one`.
* `CoreLean.Config.continuousAt_hol`.
* `CoreLean.Config.norm_val_sub_one_le`, `CoreLean.Config.norm_hol_sub_one_le_pow`,
  `CoreLean.Config.norm_hol_sub_one_le_exp`.
* `CoreLean.Config.norm_hol_sub_hol_le`.

## Implementation notes

The bound is our `List.norm_prod_sub_one_le_pow`
(`ForMathlib/Analysis/Normed/Ring/Basic.lean`) applied to the values along the path.  The norm
of `M_N(ℂ)` is the operator norm (`Matrix.Norms.L2Operator`).  `GField.continuous_hol`
(`Lattice/GField.lean`) is the continuity of the transport for gauge fields with values in `G`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace Config

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The transport along a path, read in `M_N(ℂ)`, is the product of the values along it. -/
theorem coe_hol (U : Config N n) (γ : List (Bond n)) :
    ((U.hol γ : GLN) : Mat) = (γ.map fun t ↦ ((U.val t : GLN) : Mat)).prod := by
  rw [hol, ← Units.coeHom_apply, map_list_prod, List.map_map]
  rfl

/-- The values of the trivial configuration are trivial. -/
@[simp]
theorem val_one (b : Bond n) : (1 : Config N n).val b = 1 := by
  obtain ⟨z, ρ, s⟩ := b
  cases s <;> simp [val]

/-- The transports of the trivial configuration are trivial. -/
@[simp]
theorem hol_one (γ : List (Bond n)) : (1 : Config N n).hol γ = 1 :=
  List.prod_eq_one fun _ h ↦ by obtain ⟨b, -, rfl⟩ := List.mem_map.1 h; exact val_one b

variable {X : Type*} [TopologicalSpace X]

/-- The transports of a family of configurations whose values on the positive bonds are
continuous at a point are continuous there (the values on the negative bonds are inverses). -/
theorem continuousAt_hol {U : X → Config N n} {p₀ : X}
    (hU : ∀ μ z, ContinuousAt (fun p ↦ ((U p μ z : GLN) : Mat)) p₀) (γ : List (Bond n)) :
    ContinuousAt (fun p ↦ (((U p).hol γ : GLN) : Mat)) p₀ := by
  induction γ with
  | nil => simpa only [hol, List.map_nil, List.prod_nil, Units.val_one] using continuousAt_const
  | cons t γ ih =>
    have hval : ContinuousAt (fun p ↦ (((U p).val t : GLN) : Mat)) p₀ := by
      obtain ⟨z, ρ, s⟩ := t
      cases s
      · simp only [val, Bool.false_eq_true, ↓reduceIte, ← Ring.inverse_unit]
        exact (NormedRing.inverse_continuousAt (U p₀ ρ (z - unit n ρ))).comp
          (f := fun p ↦ ((U p ρ (z - unit n ρ) : GLN) : Mat)) (hU _ _)
      · simpa only [val, ↓reduceIte] using hU _ _
    have e : (fun p ↦ (((U p).hol (t :: γ) : GLN) : Mat)) =
        fun p ↦ (((U p).val t : GLN) : Mat) * (((U p).hol γ : GLN) : Mat) := by
      funext p
      rw [coe_hol, List.map_cons, List.prod_cons, ← coe_hol]
    rw [e]
    exact hval.mul ih

/-- The value of `U` on a bond with both ends in `S` lies within `t` of `1` if the values on the
positive bonds with both ends in `S` and their inverses do. -/
theorem norm_val_sub_one_le {U : Config N n} {S : Site n → Prop} {t : ℝ}
    (hU : ∀ σ w, S w → S (w + unit n σ) →
      ‖((U σ w : GLN) : Mat) - 1‖ ≤ t ∧ ‖(((U σ w)⁻¹ : GLN) : Mat) - 1‖ ≤ t)
    {b : Bond n} (hb : S b.site ∧ S b.plus) : ‖((U.val b : GLN) : Mat) - 1‖ ≤ t := by
  obtain ⟨z, ρ, s⟩ := b
  obtain ⟨h1, h2⟩ := hb
  cases s
  · simp only [Bond.plus, Bool.false_eq_true, ↓reduceIte] at h2
    simp only [val, Bool.false_eq_true, ↓reduceIte]
    exact (hU ρ (z - unit n ρ) h2 (by rwa [sub_add_cancel])).2
  · simp only [Bond.plus, ↓reduceIte] at h2
    simp only [val, ↓reduceIte]
    exact (hU ρ z h1 h2).1

/-- **A path of a near-identity field is near the identity**: if the values of `U` on the positive
bonds with both ends in `S`, and their inverses, lie within `t` of `1`, the transport along a path
of bonds with both ends in `S` lies within `(1 + t)^{|γ|} - 1` of `1`. -/
theorem norm_hol_sub_one_le_pow {U : Config N n} {S : Site n → Prop} {t : ℝ}
    (hU : ∀ σ w, S w → S (w + unit n σ) →
      ‖((U σ w : GLN) : Mat) - 1‖ ≤ t ∧ ‖(((U σ w)⁻¹ : GLN) : Mat) - 1‖ ≤ t)
    {γ : List (Bond n)} (hγ : ∀ b ∈ γ, S b.site ∧ S b.plus) :
    ‖((U.hol γ : GLN) : Mat) - 1‖ ≤ (1 + t) ^ γ.length - 1 := by
  rw [coe_hol, ← List.length_map (f := fun b ↦ ((U.val b : GLN) : Mat))]
  refine List.norm_prod_sub_one_le_pow fun W hW ↦ ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hW
  exact norm_val_sub_one_le hU (hγ b hb)

/-- **The transports of two configurations along a path differ by at most the length of the path
times the distance of their values**, if their values along the path have norm at most `1` (as
unitary values do): `‖U'(γ) - U(γ)‖ ≤ |γ| t` (`List.norm_prod_map_sub_prod_map_le`). -/
theorem norm_hol_sub_hol_le [NeZero N] {U U' : Config N n} {t : ℝ} {γ : List (Bond n)}
    (hU : ∀ b ∈ γ, ‖((U.val b : GLN) : Mat)‖ ≤ 1) (hU' : ∀ b ∈ γ, ‖((U'.val b : GLN) : Mat)‖ ≤ 1)
    (h : ∀ b ∈ γ, ‖((U'.val b : GLN) : Mat) - ((U.val b : GLN) : Mat)‖ ≤ t) :
    ‖((U'.hol γ : GLN) : Mat) - ((U.hol γ : GLN) : Mat)‖ ≤ γ.length * t := by
  rw [coe_hol, coe_hol]
  refine (List.norm_prod_map_sub_prod_map_le γ hU' hU).trans ?_
  have := List.sum_le_length_nsmul (γ.map fun b ↦ ‖((U'.val b : GLN) : Mat) - ((U.val b : GLN) :
    Mat)‖) t fun x hx ↦ by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact h b hb
  simpa using this

/-- `norm_hol_sub_one_le_pow` with `t = e^a - 1`: the transport lies within `e^{|γ| a} - 1`
of `1`. -/
theorem norm_hol_sub_one_le_exp {U : Config N n} {S : Site n → Prop} {a : ℝ}
    (hU : ∀ σ w, S w → S (w + unit n σ) → ‖((U σ w : GLN) : Mat) - 1‖ ≤ Real.exp a - 1 ∧
      ‖(((U σ w)⁻¹ : GLN) : Mat) - 1‖ ≤ Real.exp a - 1)
    {γ : List (Bond n)} (hγ : ∀ b ∈ γ, S b.site ∧ S b.plus) :
    ‖((U.hol γ : GLN) : Mat) - 1‖ ≤ Real.exp (γ.length * a) - 1 := by
  have h := norm_hol_sub_one_le_pow hU hγ
  rwa [add_sub_cancel, ← Real.exp_nat_mul] at h

end Config

end CoreLean
