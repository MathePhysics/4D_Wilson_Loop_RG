/-
The cubes of the walks and the partition of unity of BALABAN_CORE.tex (`def:walk-cubes`(i), `lem:partition-of-unity`)
for a sequence of domains on the torus (`SeqDom`): the model of `PartitionGeometry` (the torus represented by `ℝ⁴`
with the distance `dT`, the scales `Scales`, the domains `Domains`) instantiated with the sequence.

* `qT` (the quotient `ℝ⁴ → 𝕋`), `norm_coe_eq_rep`, `dT_eq` (`dT` is the `ℓ^∞`-distance of the torus);
* `SeqDom.toScales` (`s_i = Ma_i`, `ℓ = ℓ_𝕋`, `η = a₀`), `SeqDom.toDomains` (the domains `Ω_i` pulled back to `ℝ⁴`,
  with a Dirichlet domain of `ℝ⁴` which is the whole space or a union of cubes of the grid of the scale `0`);
* `lift` (the point of `ℝ⁴` of a site of `T^{(0)}`), `qT_lift` (`qT (lift x) = S.ef x`), `dT_lift`;
* `hW`, `hW_sum`, `hW_mem`, `hW_support`, `hW_lip`, `card_le_48`: `lem:partition-of-unity`(i), (ii) and the count of
  the cubes at a point, on the fine lattice of a sequence.
-/
module

public import CoreLean.PartitionLocality
public import CoreLean.PartitionBounds
public import CoreLean.SeqDomFine

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace WalkBridge

open Lattices PartitionUnity

/-- The quotient map `ℝ⁴ → 𝕋 = (ℝ/ℓℤ)⁴`. -/
def qT (ℓ : ℝ) (x : Fin 4 → ℝ) : Tor ℓ := fun ν => (x ν : AddCircle ℓ)

lemma qT_sub (ℓ : ℝ) (x y : Fin 4 → ℝ) : qT ℓ x - qT ℓ y = qT ℓ (x - y) := by
  funext ν; simp [qT]

/-- The norm of a point of the circle is the absolute value of its representative in `(-ℓ/2, ℓ/2]`. -/
lemma norm_coe_eq_rep {ℓ : ℝ} (hℓ : 0 < ℓ) (y : ℝ) : ‖(y : AddCircle ℓ)‖ = |rep hℓ y| := by
  obtain ⟨m, hm⟩ := rep_eq_sub hℓ y
  obtain ⟨h1, h2⟩ := rep_mem hℓ y
  have hc : (y : AddCircle ℓ) = ((rep hℓ y : ℝ) : AddCircle ℓ) := by
    rw [hm, show y - m * ℓ = y + ((-m : ℤ) : ℝ) * ℓ by push_cast; ring, AddCircle.coe_add,
      coe_int_mul_period, add_zero]
  rw [hc, (AddCircle.norm_coe_eq_abs_iff _ hℓ.ne').2]
  rw [abs_of_pos hℓ, abs_le]
  constructor <;> linarith

/-- **`dT` is the `ℓ^∞`-distance of the torus.** -/
lemma dT_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (x y : Fin 4 → ℝ) : dT hℓ x y = ‖qT ℓ x - qT ℓ y‖ := by
  rw [qT_sub]
  refine le_antisymm ((dT_le_iff hℓ).2 fun μ => ?_) ((pi_norm_le_iff_of_nonneg (dT_nonneg hℓ x y)).2 fun μ => ?_)
  · rw [← norm_coe_eq_rep hℓ]
    exact norm_le_pi_norm (qT ℓ (x - y)) μ
  · show ‖((x μ - y μ : ℝ) : AddCircle ℓ)‖ ≤ dT hℓ x y
    rw [norm_coe_eq_rep hℓ]
    exact le_dT hℓ x y μ

/-! ### The scales and the domains of a sequence -/

/-- **The scales of a sequence**: the sides `s_i = Ma_i` of the grids, the torus of the side `ℓ_𝕋 = P_is_i`, the fine
spacing `η = a₀`, and the separation `R`. -/
def toScales (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) : Scales where
  L := S.L
  k := S.k
  ℓ := ellT S.L S.mT
  s i := ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k i
  P i := 2 * S.L ^ (S.mT - S.mM + (S.k - i))
  η := eta S.L S.k
  R := S.R
  hL := by have := S.three_le_L; omega
  hℓ := by unfold ellT; have : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
           positivity
  hs0 := by have := sp_pos (k := S.k) S.Lpos 0; have : (0 : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by
              exact_mod_cast pow_pos S.Lpos _
            positivity
  hsL i := by simp only [sp, pow_succ]; ring
  hP i hi := by
    refine ⟨?_, ?_⟩
    · have := pow_pos S.Lpos (S.mT - S.mM + (S.k - i)); omega
    · rw [ellT_eq S.Lpos hi]
      have e : S.mT + (S.k - i) = (S.mT - S.mM + (S.k - i)) + S.mM := by have := S.mM_le; omega
      rw [e, pow_add]
      push_cast
      ring
  hη := eta_pos S.Lpos
  hηs := by
    have h12 : (12 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hM
    have he := eta_pos (k := S.k) S.Lpos
    simp only [sp, pow_zero, one_mul]
    nlinarith
  hR := by exact_mod_cast hR

/-- The point of `ℝ⁴` of a site of `T^{(0)}`. -/
def lift (S : SeqDom) (x : Site (SequenceAverages.N0 S)) : Fin 4 → ℝ := fun ν => ((x ν).val : ℝ) * eta S.L S.k

lemma qT_lift (S : SeqDom) (x : Site (SequenceAverages.N0 S)) : qT (ellT S.L S.mT) (lift S x) = S.ef x := rfl

/-- **The domains of a sequence**, pulled back to `ℝ⁴`, with the torus as the Dirichlet domain. -/
def toDomains (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) : Domains (toScales S hM hR) where
  Ω i := qT (ellT S.L S.mT) ⁻¹' S.Ω i
  ΩD := univ
  hΩ0 := by simp [S.Ω_zero]
  hanti i := preimage_mono (S.Ω_succ i)
  hΩk := by
    show qT (ellT S.L S.mT) ⁻¹' S.Ω (S.k + 1) = ∅
    rw [S.Ω_top (S.k + 1) (Nat.lt_succ_self _), preimage_empty]
  hgrid i hi1 hik x hx := by
    obtain ⟨C, hC, hΩ⟩ := S.cubes i hi1 hik
    have hx' : qT (ellT S.L S.mT) x ∈ S.Ω i := hx
    rw [hΩ] at hx'
    obtain ⟨c, hcC, hxc⟩ := mem_iUnion₂.1 hx'
    have hc := hC hcC
    choose r hr using hc
    set a : ℝ := ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k i
    have hgc : qT (toScales S hM hR).ℓ (fun ν => (r ν : ℝ) * a) = c := by
      funext ν; exact (hr ν).symm
    refine ⟨fun ν => (r ν : ℝ) * a, fun μ => ⟨r μ, by simp only [toScales, a]; ring⟩, ?_, ?_⟩
    · show dT _ x _ ≤ a / 2
      rw [dT_eq, hgc]
      exact mem_cell.1 hxc
    · intro y hy
      show qT (ellT S.L S.mT) y ∈ S.Ω i
      have hy' : dT _ y _ ≤ a / 2 := hy
      rw [dT_eq, hgc] at hy'
      rw [hΩ]
      exact mem_iUnion₂.2 ⟨c, hcC, mem_cell.2 hy'⟩
  hsep i hi1 hik y hy y' hy' := by
    have h := S.sep i hi1 hik ⟨_, hy⟩ ⟨_, hy'⟩
    have hd := setDist_le (A := (S.Ω i)ᶜ) (B := S.Ω (i + 1)) hy hy'
    show (S.R : ℝ) * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k i) < dT _ y y'
    rw [dT_eq, ← dist_eq_norm]
    have e : (S.R : ℝ) * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k i) = ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k i := by
      push_cast; ring
    rw [e]
    exact lt_of_lt_of_le h hd
  hD := Or.inl rfl

/-! ### The partition of unity on the fine lattice of a sequence (`lem:partition-of-unity`) -/

variable (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)

/-- **`h_□` at the sites of `T^{(0)}`**, for the cubes `□ ∈ 𝒟` of the sequence (the indices `q` with `InD q`). -/
def hW (q : (toScales S hM hR).Idx) (x : Site (SequenceAverages.N0 S)) : ℝ := (toDomains S hM hR).hpu q (lift S x)

/-- The distance of the points of two sites is `a₀` times their `ℓ^∞`-distance. -/
lemma dT_lift (x y : Site (SequenceAverages.N0 S)) :
    dT (toScales S hM hR).hℓ (lift S x) (lift S y) = (Blocks.dinf x y : ℝ) * eta S.L S.k := by
  rw [dT_eq]
  exact norm_emb_sub S.Lpos (SequenceAverages.N0_eq S) x y

/-- `lem:partition-of-unity`(i): `Σ_□ h_□² = 1` at every site. -/
theorem hW_sum (x : Site (SequenceAverages.N0 S)) : ∑ q, hW S hM hR q x ^ 2 = 1 :=
  (toDomains S hM hR).pu_sum (Set.mem_univ _)

/-- `lem:partition-of-unity`(i): `0 ≤ h_□ ≤ 1`. -/
theorem hW_mem (q : (toScales S hM hR).Idx) (x : Site (SequenceAverages.N0 S)) :
    0 ≤ hW S hM hR q x ∧ hW S hM hR q x ≤ 1 :=
  (toDomains S hM hR).pu_mem q _

/-- `lem:partition-of-unity`(i): `h_□` vanishes at the sites at the distance `≥ (2/3)s_j` from the centre. -/
theorem hW_support (q : (toScales S hM hR).Idx) {x : Site (SequenceAverages.N0 S)}
    (h : 2 / 3 * (toScales S hM hR).s q.1 ≤ dT (toScales S hM hR).hℓ (lift S x) (cen ((toScales S hM hR).s q.1) q.2)) :
    hW S hM hR q x = 0 :=
  (toDomains S hM hR).pu_support q h

/-- `lem:partition-of-unity`(ii), the first differences: `|h_□(x) - h_□(x')| ≤ C_h a₀ d_∞(x, x')/(Ma_j)`, with
`C_h` depending on `L` only. -/
theorem hW_lip {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (q : (toScales S hM hR).Idx) (x x' : Site (SequenceAverages.N0 S)) :
    |hW S hM hR q x - hW S hM hR q x'| ≤
      (776 * max C 3 * S.L + 3) / (toScales S hM hR).s q.1 * ((Blocks.dinf x x' : ℝ) * eta S.L S.k) := by
  have h := (toDomains S hM hR).pu_lip hC0 hC q (lift S x) (lift S x')
  rwa [dT_lift] at h

/-- **The count**: at a site of a cube of `𝒟`, at most `48` cubes of `𝒟` have `φ_□ ≠ 0`. -/
theorem card_le_48 {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q) {x : Site (SequenceAverages.N0 S)}
    (hx : dT (toScales S hM hR).hℓ (lift S x) (cen ((toScales S hM hR).s q.1) q.2) ≤ (toScales S hM hR).s q.1) :
    ((toDomains S hM hR).T (lift S x)).card ≤ 48 :=
  (toDomains S hM hR).card_T_le hq hx

end WalkBridge
end CoreLean

end
