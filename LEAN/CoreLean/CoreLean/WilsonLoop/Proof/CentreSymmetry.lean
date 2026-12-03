import CoreLean.WilsonLoop.Proof.LatticeInvariance
import CoreLean.WilsonLoop.Proof.RefineLift
import CoreLean.WilsonLoop.RGConstruction
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The centre symmetry and loops which wind around the torus

This file proves [WL] Remark `rem:winding` ("Loops Which Wind around the Torus", l.189-195).
For `z` in the centre of the gauge group and a direction `μ`, let `τ` be the map of the gauge
fields which multiplies `U(b)` by `z` on the positive bonds `b = (x, x + e_μ)` with `x_μ = 0` and
leaves the other positive bonds unchanged.  It preserves the measure of the lattice theory, and
it multiplies the holonomy of a loop `C` by `z ^ w_μ(C)`, where `w(C)` is the winding vector.
Hence `𝔼[W_𝒞] = ∏ᵢ ω_{πᵢ}(z) ^ w_μ(Cᵢ) 𝔼[W_𝒞]`, and the expectation of the observable of an
ensemble vanishes unless the product is `1` ([WL] `eq:centre-condition`).

## Main definitions

* `CoreLean.WilsonLoop.Irrep.centralCharacter`: the central character `ω_π` of an irreducible
  representation, a homomorphism from the centre of `G` to `ℂ`.
* `CoreLean.Bond.crossing`: the signed number of times, `1`, `0` or `-1`, a bond crosses the
  hyperplane between `x_μ = 0` and `x_μ = 1` forwards.
* `CoreLean.WilsonLoop.centreTwist`: the map `τ`.
* `CoreLean.WilsonLoop.Ensemble.centrePhase`: the number `∏ᵢ ω_{πᵢ}(z) ^ w_μ(Cᵢ)` of
  [WL] `eq:centre-condition`.

## Main results

* `CoreLean.WilsonLoop.Irrep.toHom_center`: Schur's lemma, `π(z) = ω_π(z) 1` for central `z`.
* `CoreLean.WilsonLoop.Irrep.character_center_mul`: `χ(z g) = ω_π(z) χ(g)`.
* `CoreLean.WilsonLoop.Irrep.norm_centralCharacter`: `|ω_π(z)| = 1`.
* `CoreLean.WilsonLoop.measurePreserving_centreTwist`: `τ` preserves the product of the Haar
  measures.
* `CoreLean.WilsonLoop.plaq_centreTwist`, `CoreLean.WilsonLoop.action_centreTwist`: `τ` preserves
  `U(∂p)` for every plaquette `p`, and the action.
* `CoreLean.WilsonLoop.expect_comp_centreTwist`,
  `CoreLean.WilsonLoop.measurePreserving_centreTwist_gibbsMeasure`: `τ` preserves the lattice
  theory.
* `CoreLean.WilsonLoop.Loop.sum_crossing`: a loop crosses the hyperplane `w_μ(C)` times more
  often forwards than backwards.
* `CoreLean.WilsonLoop.Loop.hol_centreTwist`: `(τU)(C) = z ^ w_μ(C) U(C)`.
* `CoreLean.WilsonLoop.Ensemble.expect_observable_eq_centre_mul`:
  `𝔼[W_𝒞] = ∏ᵢ ω_{πᵢ}(z) ^ w_μ(Cᵢ) 𝔼[W_𝒞]`.
* `CoreLean.WilsonLoop.Ensemble.expect_observable_eq_zero`,
  `CoreLean.WilsonLoop.RGConstruction.renormExpect_eq_zero`: the expectation of the observable
  and the renormalised expectation vanish if [WL] `eq:centre-condition` fails for some `z` and
  some `μ`.

## Implementation notes

* The crossings are counted with the *height* `⌊(x̃_μ - 1) / n⌋` of a site `x̃` of the lift of
  the loop to `ℤ⁴`: the height increases by `1` along the bonds on which `τ` acts and is constant
  along the other bonds, so that the product of the factors `z ^ {± 1}` along a loop telescopes
  to `z` to the power of the difference of the heights of `x̃_P = x̃_0 + n w(C)` and of `x̃_0`.
* The central character is defined as the normalised character on the centre; by Schur's lemma
  it is the scalar by which the centre acts.
-/

open MeasureTheory

noncomputable section

/-- For `n > 0`, the quotients of `y` and of `y - 1` by `n` differ, by one, if and only if `n`
divides `y`. -/
theorem Int.ediv_sub_sub_one_ediv {n : ℤ} (hn : 0 < n) (y : ℤ) :
    y / n - (y - 1) / n = if n ∣ y then 1 else 0 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have h1 : (n * k - 1) / n = k - 1 :=
      ((Int.ediv_emod_unique hn (r := n - 1)).2 ⟨by ring, by omega, by omega⟩).1
    rw [h1, Int.mul_ediv_cancel_left _ hn.ne']
    ring
  · have hpos : 0 < y % n := (Int.emod_pos_of_not_dvd h).resolve_left hn.ne'
    have hlt : y % n < n := Int.emod_lt_of_pos y hn
    have h1 : (y - 1) / n = y / n :=
      ((Int.ediv_emod_unique hn (r := y % n - 1)).2
        ⟨by linarith [Int.emod_add_mul_ediv y n], by omega, by omega⟩).1
    rw [h1, sub_self]

namespace CoreLean

variable {N n : ℕ}

/-- The signed number of times a bond crosses the hyperplane between `x_μ = 0` and `x_μ = 1`
forwards: `1` for the positive bond `(x, x + e_μ)` with `x_μ = 0`, `-1` for the reversed bond,
which is the negative bond `(x, x - e_μ)` with `x_μ = 1`, and `0` for every other bond
([WL] `rem:winding`). -/
def Bond.crossing (μ : Fin 4) (b : Bond n) : ℤ :=
  if b.dir = μ then
    if b.pos then (if b.site μ = 0 then 1 else 0) else (if b.site μ = 1 then -1 else 0)
  else 0

/-- The boundary of a plaquette crosses the hyperplane as often forwards as backwards
([WL] `rem:winding`). -/
theorem sum_crossing_plaqPath (μ α β : Fin 4) (x : Site n) :
    ((plaqPath α β x).map (Bond.crossing μ)).sum = 0 := by
  have key : ∀ (p q : Prop) [Decidable p] [Decidable q],
      ((if p then (1 : ℤ) else 0) + ((if q then 1 else 0) +
        ((if q then -1 else 0) + if p then -1 else 0))) = 0 := by
    intro p q _ _
    split_ifs <;> rfl
  by_cases hα : α = μ <;> by_cases hβ : β = μ
  · rw [hα, hβ]
    have h1 : x μ + (1 + 1) = 1 ↔ x μ + 1 = 0 := by rw [← add_assoc, add_eq_right]
    simpa [plaqPath, Bond.crossing, unit, h1, add_assoc] using key (x μ = 0) (x μ + 1 = 0)
  all_goals by_cases hx : x μ = 0 <;>
    simp [plaqPath, Bond.crossing, unit, hα, hβ, hx, add_assoc]

namespace WilsonLoop

variable {G : GaugeGroup N}

/-! ### Schur's lemma and the central character -/

namespace Irrep

variable (π : Irrep G)

/-- **Schur's lemma** for the centre: an irreducible representation maps a central element to a
multiple of the identity ([WL] `rem:winding`). -/
theorem exists_toHom_center_eq_smul (z : Subgroup.center G.carrier) :
    ∃ ω : ℂ, (π.toHom z : Matrix (Fin π.dim) (Fin π.dim) ℂ) = ω • 1 := by
  have : NeZero π.dim := ⟨π.dim_pos.ne'⟩
  set A : Matrix (Fin π.dim) (Fin π.dim) ℂ := (π.toHom z : Matrix (Fin π.dim) (Fin π.dim) ℂ)
    with hA
  obtain ⟨ω, hω⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  refine ⟨ω, ?_⟩
  have hcomm : ∀ g : G.carrier, A * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) =
      (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) * A := by
    intro g
    rw [hA, ← Submonoid.coe_mul, ← Submonoid.coe_mul, ← map_mul, ← map_mul,
      Subgroup.mem_center_iff.1 z.2 g]
  have hinv : ∀ g : G.carrier, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' A) ω,
      (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ).mulVec v ∈
        Module.End.eigenspace (Matrix.toLin' A) ω := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases π.irreducible _ hinv with h | h
  · exact absurd h hω
  · refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    have hv : v ∈ Module.End.eigenspace (Matrix.toLin' A) ω := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [hv, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The normalised character of the identity is `1`. -/
theorem character_one : π.character 1 = 1 := by
  have h : (π.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.2 π.dim_pos.ne'
  simp [character, ntr, h]

/-- The normalised character on a central element is the scalar by which the element acts. -/
theorem toHom_center_eq_character_smul (z : Subgroup.center G.carrier) :
    (π.toHom z : Matrix (Fin π.dim) (Fin π.dim) ℂ) = π.character z • 1 := by
  obtain ⟨ω, hω⟩ := π.exists_toHom_center_eq_smul z
  have h : (π.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.2 π.dim_pos.ne'
  have hχ : π.character z = ω := by
    rw [character, ntr, hω, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp
  rw [hχ, hω]

/-- `χ(z g) = χ(z) χ(g)` for a central element `z`. -/
theorem character_center_mul' (z : Subgroup.center G.carrier) (g : G.carrier) :
    π.character (z * g) = π.character z * π.character g := by
  have h := π.toHom_center_eq_character_smul z
  rw [character, map_mul, Submonoid.coe_mul, h, Matrix.smul_mul, Matrix.one_mul, ntr,
    Matrix.trace_smul, smul_eq_mul, mul_left_comm]
  rfl

/-- The central character `ω_π` of an irreducible representation: `π(z) = ω_π(z) 1` for `z` in
the centre of `G` ([WL] `rem:winding`).  It is defined as the normalised character on the
centre; see `CoreLean.WilsonLoop.Irrep.toHom_center`. -/
def centralCharacter : Subgroup.center G.carrier →* ℂ where
  toFun z := π.character z
  map_one' := π.character_one
  map_mul' z z' := π.character_center_mul' z z'

theorem centralCharacter_apply (z : Subgroup.center G.carrier) :
    π.centralCharacter z = π.character z := rfl

/-- **Schur's lemma** for the centre: `π(z) = ω_π(z) 1` ([WL] `rem:winding`). -/
theorem toHom_center (z : Subgroup.center G.carrier) :
    (π.toHom z : Matrix (Fin π.dim) (Fin π.dim) ℂ) = π.centralCharacter z • 1 :=
  π.toHom_center_eq_character_smul z

/-- `χ(z g) = ω_π(z) χ(g)` for `z` in the centre of `G` ([WL] `rem:winding`). -/
theorem character_center_mul (z : Subgroup.center G.carrier) (g : G.carrier) :
    π.character (z * g) = π.centralCharacter z * π.character g :=
  π.character_center_mul' z g

/-- `|ω_π(z)| = 1` ([WL] `rem:winding`). -/
theorem norm_centralCharacter (z : Subgroup.center G.carrier) : ‖π.centralCharacter z‖ = 1 := by
  have h1 : π.centralCharacter z * π.centralCharacter z⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : ‖π.centralCharacter z‖ ≤ 1 := π.norm_character_le_one _
  have h3 : ‖π.centralCharacter z⁻¹‖ ≤ 1 := π.norm_character_le_one _
  have h4 : ‖π.centralCharacter z‖ * ‖π.centralCharacter z⁻¹‖ = 1 := by
    rw [← norm_mul, h1, norm_one]
  nlinarith [norm_nonneg (π.centralCharacter z), norm_nonneg (π.centralCharacter z⁻¹)]

/-- `ω_π(z ^ k) = ω_π(z) ^ k` for every integer `k`. -/
theorem centralCharacter_zpow (z : Subgroup.center G.carrier) (k : ℤ) :
    π.centralCharacter (z ^ k) = π.centralCharacter z ^ k := by
  refine map_zpow' π.centralCharacter (fun x ↦ ?_) z k
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, inv_mul_cancel, map_one]

/-- `χ(z ^ k g) = ω_π(z) ^ k χ(g)` for `z` in the centre of `G` and every integer `k`. -/
theorem character_center_zpow_mul (z : Subgroup.center G.carrier) (k : ℤ) (g : G.carrier) :
    π.character ((z : G.carrier) ^ k * g) = π.centralCharacter z ^ k * π.character g := by
  rw [← π.centralCharacter_zpow, ← π.character_center_mul, Subgroup.coe_zpow]

end Irrep

/-! ### The map `τ` -/

/-- The map `τ` of the gauge fields which multiplies `U(b)` by `z` on the positive bonds
`b = (x, x + e_μ)` with `x_μ = 0` and leaves `U` unchanged on the other positive bonds
([WL] `rem:winding`). -/
def centreTwist (z : Subgroup.center G.carrier) (μ : Fin 4) (V : GField G n) : GField G n :=
  fun ν x ↦ if ν = μ ∧ x μ = 0 then (z : G.carrier) * V ν x else V ν x

section Twist

variable (z : Subgroup.center G.carrier) (μ : Fin 4)

/-- The powers of a central element commute with every element of the group. -/
theorem zpow_center_mul_comm (k : ℤ) (g : G.carrier) :
    g * (z : G.carrier) ^ k = (z : G.carrier) ^ k * g :=
  Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ z.2 k) g

/-- The value of a gauge field on a negative bond. -/
theorem GField.val_neg (V : GField G n) (x : Site n) (ν : Fin 4) :
    V.val ⟨x, ν, false⟩ = (V ν (x - unit n ν))⁻¹ := by
  ext1; simp [Config.val, GField.toConfig]

/-- `(τU)(b) = z ^ c U(b)` on every bond `b`, where `c` is the signed number of the crossings
of the hyperplane by `b`. -/
theorem val_centreTwist (V : GField G n) (b : Bond n) :
    (centreTwist z μ V).val b = (z : G.carrier) ^ b.crossing μ * V.val b := by
  obtain ⟨x, ν, s⟩ := b
  cases s
  · rw [GField.val_neg, GField.val_neg]
    by_cases hν : ν = μ
    · subst hν
      by_cases hx : x ν = 1
      · have hx' : (x - unit n ν) ν = 0 := by simp [unit, hx]
        simp only [centreTwist, Bond.crossing, hx, hx', and_self, ite_true, Bool.false_eq_true,
          ite_false, mul_inv_rev, zpow_neg, zpow_one]
        exact Subgroup.mem_center_iff.1 (inv_mem z.2) _
      · have hx' : ¬ (x - unit n ν) ν = 0 := by simpa [unit, sub_eq_zero] using hx
        simp only [centreTwist, Bond.crossing, hx, hx', and_false, ite_true, Bool.false_eq_true,
          ite_false, zpow_zero, one_mul]
    · simp [centreTwist, Bond.crossing, hν]
  · rw [GField.val_pos, GField.val_pos]
    by_cases hν : ν = μ
    · subst hν
      by_cases hx : x ν = 0 <;> simp [centreTwist, Bond.crossing, hx]
    · simp [centreTwist, Bond.crossing, hν]

/-- `(τU)(γ) = z ^ c U(γ)` on every path `γ`, where `c` is the signed number of the crossings of
the hyperplane by `γ`. -/
theorem hol_centreTwist (V : GField G n) (γ : List (Bond n)) :
    (centreTwist z μ V).hol γ = (z : G.carrier) ^ (γ.map (Bond.crossing μ)).sum * V.hol γ := by
  simp only [GField.hol_eq_prod]
  induction γ with
  | nil => simp
  | cons b γ ih =>
    rw [List.map_cons, List.prod_cons, ih, val_centreTwist, List.map_cons, List.sum_cons,
      zpow_add, List.map_cons, List.prod_cons, mul_assoc, ← mul_assoc (V.val b),
      zpow_center_mul_comm, mul_assoc, mul_assoc]

/-- `τ` preserves `U(∂p)` for every plaquette `p`: the boundary of `p` contains none of the
bonds on which `τ` acts, or it contains two of them, which it traverses in opposite directions
([WL] `rem:winding`). -/
theorem plaq_centreTwist (V : GField G n) (α β : Fin 4) (x : Site n) :
    plaq (centreTwist z μ V).toConfig α β x = plaq V.toConfig α β x := by
  have h := hol_centreTwist z μ V (plaqPath α β x)
  rw [sum_crossing_plaqPath, zpow_zero, one_mul] at h
  exact congrArg Subtype.val h

/-- `τ` preserves the action ([WL] `rem:winding`). -/
theorem action_centreTwist [NeZero n] (V : GField G n) :
    action (centreTwist z μ V).toConfig = action V.toConfig := by
  simp only [action, actionTerm, plaq_centreTwist]

/-- `τ` preserves the weight of the lattice theory. -/
@[simp]
theorem gibbsWeight_centreTwist [NeZero n] (β : ℝ) (V : GField G n) :
    gibbsWeight G β (centreTwist z μ V) = gibbsWeight G β V := by
  rw [gibbsWeight, action_centreTwist, gibbsWeight]

/-- The map `τ` for `z⁻¹` is the inverse of the map `τ` for `z`. -/
@[simp]
theorem centreTwist_inv_centreTwist (V : GField G n) :
    centreTwist z⁻¹ μ (centreTwist z μ V) = V := by
  funext ν x
  unfold centreTwist
  split_ifs <;> simp

theorem centreTwist_injective :
    Function.Injective (centreTwist z μ : GField G n → GField G n) :=
  Function.LeftInverse.injective (centreTwist_inv_centreTwist z μ)

/-- The gauge field `τU` depends continuously on `U`. -/
theorem continuous_centreTwist :
    Continuous (centreTwist z μ : GField G n → GField G n) := by
  refine continuous_pi fun ν ↦ continuous_pi fun x ↦ ?_
  unfold centreTwist
  split_ifs <;> fun_prop

variable [NeZero n] [CompactSpace G.carrier]

/-- The map `τ` is a measurable embedding of the space of the gauge fields. -/
theorem measurableEmbedding_centreTwist :
    MeasurableEmbedding (centreTwist z μ : GField G n → GField G n) :=
  ((continuous_centreTwist z μ).isClosedEmbedding (centreTwist_injective z μ)).measurableEmbedding

/-- The map `τ` preserves the product of the Haar measures, because the Haar measure is
invariant under the translation by `z` ([WL] `rem:winding`). -/
theorem measurePreserving_centreTwist :
    MeasurePreserving (centreTwist z μ : GField G n → GField G n) (haarField G n)
      (haarField G n) := by
  -- the action on the value on one bond
  let φ : Fin 4 → Site n → G.carrier → G.carrier := fun ν x g ↦
    if ν = μ ∧ x μ = 0 then (z : G.carrier) * g else g
  have hφ : ∀ ν x, MeasurePreserving (φ ν x) (haar G) (haar G) := by
    intro ν x
    by_cases h : ν = μ ∧ x μ = 0
    · have e : φ ν x = fun g ↦ (z : G.carrier) * g := by
        funext g
        simp only [φ, h, and_self, ↓reduceIte]
      rw [e]
      exact measurePreserving_mul_left (haar G) (z : G.carrier)
    · have e : φ ν x = id := by
        funext g
        simp only [φ, h, ↓reduceIte, id]
      rw [e]
      exact MeasurePreserving.id (haar G)
  have h1 : ∀ ν, MeasurePreserving (fun (W : Site n → G.carrier) x ↦ φ ν x (W x))
      (Measure.pi fun _ ↦ haar G) (Measure.pi fun _ ↦ haar G) :=
    fun ν ↦ measurePreserving_pi _ _ (hφ ν)
  exact measurePreserving_pi _ _ h1

/-- The lattice theory is invariant under the map `τ`: `𝔼[F ∘ τ] = 𝔼[F]` for every function `F`
of the gauge field ([WL] `rem:winding`). -/
theorem expect_comp_centreTwist (β : ℝ) (f : GField G n → ℂ) :
    expect G n β (fun V ↦ f (centreTwist z μ V)) = expect G n β f := by
  unfold expect
  congr 1
  simpa only [action_centreTwist] using (measurePreserving_centreTwist z μ).integral_comp
    (measurableEmbedding_centreTwist z μ)
    fun V ↦ (Real.exp (-β * (action V.toConfig).re) : ℂ) * f V

/-- The Gibbs measure is invariant under the map `τ` ([WL] `rem:winding`). -/
theorem measurePreserving_centreTwist_gibbsMeasure (β : ℝ) :
    MeasurePreserving (centreTwist z μ : GField G n → GField G n) (gibbsMeasure G n β)
      (gibbsMeasure G n β) := by
  have hm := (measurableEmbedding_centreTwist (n := n) z μ).measurable
  refine ⟨hm, ?_⟩
  have hw : Measurable fun V : GField G n ↦ ((gibbsWeight G β V).toNNReal : ENNReal) :=
    (continuous_gibbsWeight G β).measurable.real_toNNReal.coe_nnreal_ennreal
  ext s hs
  rw [Measure.map_apply hm hs]
  simp only [gibbsMeasure, FunLike.coe_smul, Pi.smul_apply, withDensity_apply _ (hm hs),
    withDensity_apply _ hs]
  congr 1
  rw [← (measurePreserving_centreTwist z μ).setLIntegral_comp_preimage hs hw]
  simp

end Twist

/-! ### The crossings of a loop -/

namespace Loop

/-- The height of the site `x̃_i` of the lift of a loop over the hyperplanes `x̃_μ ∈ 1 + n ℤ`:
it increases by `1` along the bonds from `x̃_μ ∈ n ℤ` to `x̃_μ ∈ 1 + n ℤ` and is constant along the
other bonds. -/
def height (C : Loop n) (μ : Fin 4) (i : ℕ) : ℤ := (C.liftSite i μ - 1) / n

variable [NeZero n] (C : Loop n) (μ : Fin 4)

/-- The signed number of the crossings of a bond of a loop is the increase of the height of the
lift along it. -/
theorem crossing_getElem (i : ℕ) :
    (C.bonds[i % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos)).crossing μ =
      C.height μ (i + 1) - C.height μ i := by
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hcast := C.liftSite_cast i μ
  have hsucc := congrFun (C.liftSite_succ i) μ
  rw [Pi.add_apply, C.orientAt_eq_getElem] at hsucc
  generalize C.bonds[i % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos) = b at hcast hsucc ⊢
  obtain ⟨x, ν, s⟩ := b
  simp only [Bond.orient] at hsucc
  simp only at hcast
  unfold height Bond.crossing
  rw [hsucc]
  by_cases hν : ν = μ
  · subst hν
    cases s
    · have h1 : x ν = 1 ↔ (n : ℤ) ∣ C.liftSite i ν - 1 := by
        rw [← hcast, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one,
          sub_eq_zero]
      have h2 := Int.ediv_sub_sub_one_ediv hn (C.liftSite i ν - 1)
      simp only [orientVec, Bool.false_eq_true, ite_false, Pi.neg_apply, Pi.single_eq_same,
        ite_true, h1]
      rw [show C.liftSite i ν + -1 - 1 = C.liftSite i ν - 1 - 1 by ring]
      split_ifs at h2 ⊢ <;> omega
    · have h1 : x ν = 0 ↔ (n : ℤ) ∣ C.liftSite i ν := by
        rw [← hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h2 := Int.ediv_sub_sub_one_ediv hn (C.liftSite i ν)
      simp only [orientVec, ite_true, Pi.single_eq_same, h1, add_sub_cancel_right]
      split_ifs at h2 ⊢ <;> omega
  · have h0 : orientVec (ν, s) μ = 0 := by
      unfold orientVec
      cases s <;> simp [Ne.symm hν]
    simp [hν, h0]

/-- A loop traverses the bonds `(x, x + e_μ)` with `x_μ = 0` exactly `w_μ(C)` times more often
forwards than backwards ([WL] `rem:winding`). -/
theorem sum_crossing : (C.bonds.map (Bond.crossing μ)).sum = C.winding μ := by
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hP : C.bonds ≠ [] := C.bonds_ne_nil
  rw [← sum_range_getD C.bonds (Bond.crossing μ) (C.bonds.head hP)]
  have h : ∀ i ∈ Finset.range C.bonds.length,
      (C.bonds.getD i (C.bonds.head hP)).crossing μ = C.height μ (i + 1) - C.height μ i := by
    intro i hi
    have hi' : i < C.bonds.length := Finset.mem_range.1 hi
    rw [← C.crossing_getElem μ i, List.getD_eq_getElem _ _ hi']
    congr 1
    exact C.getElem_congr hi' (Nat.mod_eq_of_lt hi').symm
  rw [Finset.sum_congr rfl h, Finset.sum_range_sub]
  have hper := C.liftSite_add_perimeter_apply 0 μ
  rw [Nat.zero_add] at hper
  change (C.liftSite C.perimeter μ - 1) / n - (C.liftSite 0 μ - 1) / n = _
  rw [hper, add_sub_right_comm, Int.add_mul_ediv_left _ _ hn]
  ring

/-- A loop read on a finer lattice has the same winding vector. -/
theorem winding_refine (r : ℕ) (hr : 0 < r) : (C.refine r hr).winding = C.winding := by
  funext ν
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have h0 := C.liftSite_refine_mul r hr 0 ν
  rw [Nat.mul_zero] at h0
  unfold winding
  rw [C.perimeter_refine r hr, C.liftSite_refine_mul r hr, h0, ← mul_sub, Nat.cast_mul,
    Int.mul_ediv_mul_of_pos _ _ hr']

variable {G : GaugeGroup N}

/-- **[WL] `rem:winding`**: `(τU)(C) = z ^ w_μ(C) U(C)` for a loop `C` read on a finer lattice,
where `w(C)` is the winding vector of `C`. -/
theorem hol_centreTwist {r : ℕ} (hr : 0 < r) (z : Subgroup.center G.carrier)
    (V : GField G (r * n)) :
    C.hol r (centreTwist z μ V) = (z : G.carrier) ^ C.winding μ * C.hol r V := by
  have : NeZero (r * n) := ⟨Nat.mul_ne_zero hr.ne' (NeZero.ne n)⟩
  have h := (C.refine r hr).sum_crossing μ
  rw [C.winding_refine r hr] at h
  rw [← h]
  exact WilsonLoop.hol_centreTwist z μ V _

end Loop

/-! ### The expectation of the observable of an ensemble -/

namespace Ensemble

variable [NeZero n] (E : Ensemble n G) (z : Subgroup.center G.carrier) (μ : Fin 4)

/-- The number `∏ᵢ ω_{πᵢ}(z) ^ w_μ(Cᵢ)` of [WL] `eq:centre-condition`. -/
def centrePhase : ℂ :=
  (E.loops.map fun p ↦ p.2.centralCharacter z ^ p.1.winding μ).prod

/-- `W_𝒞(τU) = ∏ᵢ ω_{πᵢ}(z) ^ w_μ(Cᵢ) W_𝒞(U)` ([WL] `rem:winding`). -/
theorem observable_centreTwist {r : ℕ} (hr : 0 < r) (V : GField G (r * n)) :
    E.observable r (centreTwist z μ V) = E.centrePhase z μ * E.observable r V := by
  unfold observable centrePhase
  rw [← List.prod_map_mul]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  rw [p.1.hol_centreTwist μ hr, p.2.character_center_zpow_mul]

variable [CompactSpace G.carrier]

/-- **[WL] `rem:winding`**: `𝔼[W_𝒞] = ∏ᵢ ω_{πᵢ}(z) ^ w_μ(Cᵢ) 𝔼[W_𝒞]` for every `z` in the centre
of `G` and every direction `μ`. -/
theorem expect_observable_eq_centre_mul (r : ℕ) [NeZero (r * n)] (β : ℝ) :
    expect G (r * n) β (E.observable r) =
      E.centrePhase z μ * expect G (r * n) β (E.observable r) := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun h ↦ NeZero.ne (r * n) (by rw [h, Nat.zero_mul])
  conv_lhs => rw [← expect_comp_centreTwist z μ β (E.observable r)]
  simp only [E.observable_centreTwist z μ hr, expect_const_mul]

/-- **[WL] `rem:winding`**: the expectation of the observable of an ensemble vanishes unless
`∏ᵢ ω_{πᵢ}(z) ^ w_μ(Cᵢ) = 1` for all `z` in the centre of `G` and all directions `μ`
([WL] `eq:centre-condition`). -/
theorem expect_observable_eq_zero (r : ℕ) [NeZero (r * n)] (β : ℝ)
    (h : E.centrePhase z μ ≠ 1) : expect G (r * n) β (E.observable r) = 0 := by
  have h1 := E.expect_observable_eq_centre_mul z μ r β
  have h2 : (1 - E.centrePhase z μ) * expect G (r * n) β (E.observable r) = 0 := by
    linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm h))

end Ensemble

/-- **[WL] `rem:winding`**: the renormalised expectations `W_K(𝒞)` vanish unless
`∏ᵢ ω_{πᵢ}(z) ^ w_μ(Cᵢ) = 1` for all `z` in the centre of `G` and all directions `μ`
([WL] `eq:centre-condition`). -/
theorem RGConstruction.renormExpect_eq_zero {L : ℕ} [NeZero L] [CompactSpace G.carrier]
    (rg : RGConstruction G L) (mT q : ℕ) (gbar : ℝ) (E : Ensemble (2 * L ^ (mT + q)) G) (K : ℕ)
    (z : Subgroup.center G.carrier) (μ : Fin 4) (h : E.centrePhase z μ ≠ 1) :
    rg.renormExpect mT q gbar E K = 0 := by
  rw [rg.renormExpect_eq, WilsonLoop.renormExpect]
  change expect G _ _ (E.observable _) / _ = 0
  rw [E.expect_observable_eq_zero z μ _ _ h, zero_div]

end WilsonLoop

end CoreLean
