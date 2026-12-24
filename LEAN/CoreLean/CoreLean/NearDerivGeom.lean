module

public import CoreLean.NearDerivBase
public import CoreLean.CubeInner
public import CoreLean.CubeLayer
public import CoreLean.P3B14a

@[expose] public section

/-! # `prop:near-derivatives`: `Z^{∼−1}` lies in the top layer and the inner domain of `𝖲_j`

Proof of `prop:near-derivatives`, first paragraph: "The set `X ⊂ Z^{∼−1}` lies in its top domain, in the layer `j`. […]
every point at an `ℓ^∞`-distance of at least `t_l` from the complement of `Z` lies in `Ω_l(Z)` […] and the points of
`Z^{∼−1}` are at a distance of at least `Ma_n` from the complement of `Z`."

The induction on `l` is `minimalDomain_deep` with the depth `D_l = minDepth l` in place of `t_l`, and `D_j + M_ca_j <
Ma_{n−1}` for `j ⩽ n` is `minDepth_bound`. Since `Ma_n = L·Ma_{n−1} ⩾ 3Ma_{n−1}` and `M ⩾ 60`, the depth `½Ma_n` (that of
the sets `X'` of (v), and that of `Z^{∼−1}`, `zone_far_half`) exceeds `D_j` by more than the `2a₀` of the sites used in the
norms on `X` (`zone_sc`). These sites also lie in the inner domain of the chart, at the depth `(22 + 5R₁)M₁a₀` in `Z`,
because `(22 + 5R₁)M₁ + 2 ⩽ M` (`zone_inner`). The statements take the depth `½Ma_n` as their hypothesis.
* `zone_far`, `zone_far_half`, `gridSide_facts`, `zone_sc`, `zone_inner`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational
  StepCubes WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (S : SeqDom)

/-- **The points of `Z^{∼−1}` are at a distance of at least `Ma_n` from the complement of `Z`.** -/
theorem zone_far {n : ℕ} (hnk : n ≤ S.k) {Z X : Set (Tor (ellT S.L S.mT))}
    (hX : X ⊆ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Z) {z w : Tor (ellT S.L S.mT)} (hz : z ∈ X) (hw : w ∉ Z) :
    gridSide S (S.L ^ S.mM) n ≤ dist z w :=
  tildeNeg_far S (gridSide_pos S S.mM n)
    (by have := S.Lpos; positivity : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)))
    (ellT_eq_gridSide S (by have := S.mM_le; omega)) (hX hz) hw

/-- **`Z^{∼−1}` is at a distance of at least `½Ma_n` from the complement of `Z`.** -/
theorem zone_far_half {n : ℕ} (hnk : n ≤ S.k) {Z X : Set (Tor (ellT S.L S.mT))}
    (hX : X ⊆ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Z) :
    ∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w := fun z hz w hw => by
  have h := zone_far S hnk hX hz hw
  have := gridSide_pos S S.mM n
  linarith only [h, this]

/-- `M ⩾ 60`, `Ma_n = L·Ma_{n−1}`, and `Ma₀ ⩽ Ma_{n−1}`. -/
theorem gridSide_facts {hG : G.LieInput} (Q : PairSetting hG S) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {n : ℕ} (hn1 : 1 ≤ n) :
    (60 : ℝ) ≤ (S.L : ℝ) ^ S.mM ∧
      gridSide S (S.L ^ S.mM) n = (S.L : ℝ) * gridSide S (S.L ^ S.mM) (n - 1) ∧
      (S.L : ℝ) ^ S.mM * a0 S ≤ gridSide S (S.L ^ S.mM) (n - 1) := by
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL1 : (1 : ℝ) ≤ S.L := by linarith only [hL3]
  have ha := a0_pos S
  have hMr : 2 * (27 + (S.L : ℝ)) * (S.L : ℝ) ^ Q.mc ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
  have hmc : (1 : ℝ) ≤ (S.L : ℝ) ^ Q.mc := one_le_pow₀ hL1
  refine ⟨by nlinarith only [hMr, hmc, hL3], ?_, ?_⟩
  · unfold gridSide
    rw [show sp S.L S.k n = (S.L : ℝ) ^ n * a0 S from rfl,
      show sp S.L S.k (n - 1) = (S.L : ℝ) ^ (n - 1) * a0 S from rfl]
    have e : (S.L : ℝ) ^ n = (S.L : ℝ) * (S.L : ℝ) ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]; push_cast; ring
  · unfold gridSide
    rw [show sp S.L S.k (n - 1) = (S.L : ℝ) ^ (n - 1) * a0 S from rfl]
    push_cast
    have : (1 : ℝ) ≤ (S.L : ℝ) ^ (n - 1) := one_le_pow₀ hL1
    have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by positivity
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ha.le this) h0

/-- **The sites within `2a₀` of a set at the depth `½Ma_n` in `Z` have the scale `j` in `𝖲_j`**, for `1 ⩽ j ⩽ n`. -/
theorem zone_sc {hG : G.LieInput} (Q : PairSetting hG S) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {n j : ℕ} (hnk : n ≤ S.k) (hj1 : 1 ≤ j) (hjn : j ≤ n) {Z X : Set (Tor (ellT S.L S.mT))}
    (hfar : ∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) {z₀ : Tor (ellT S.L S.mT)} (hz₀ : z₀ ∈ X)
    (x : Site (SequenceAverages.N0 S)) (hx : dist (S.ef x) z₀ ≤ 2 * a0 S) :
    (zoneT S Q Z j (hjn.trans hnk)).toDomSeq.sc x = j := by
  have hj : j ≤ S.k := hjn.trans hnk
  have hbound := minDepth_bound S Q.m₁_le hM hj1 (show j ≤ (n - 1) + 1 by omega)
  obtain ⟨h60, hG1, hG2⟩ := gridSide_facts S Q hM (hj1.trans hjn)
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have ha := a0_pos S
  have hc := gridSide_pos S Q.mc j
  have htop : S.ef x ∈ minimalDomain S Q.P.m₁ Q.mc Z j := by
    refine minimalDomain_deep S Q.P.m₁ Q.mc Z j hj1 (S.ef x) fun w hw => ?_
    have h1 := hfar z₀ hz₀ w hw
    have h3 := dist_triangle z₀ (S.ef x) w
    rw [dist_comm] at hx
    have hG0 : 0 ≤ gridSide S (S.L ^ S.mM) (n - 1) := (gridSide_pos S S.mM (n - 1)).le
    have h4 : 3 * gridSide S (S.L ^ S.mM) (n - 1) ≤ gridSide S (S.L ^ S.mM) n := by
      rw [hG1]; exact mul_le_mul_of_nonneg_right hL3 hG0
    have h5 : 60 * a0 S ≤ gridSide S (S.L ^ S.mM) (n - 1) :=
      le_trans (mul_le_mul_of_nonneg_right h60 ha.le) hG2
    linarith only [h1, h3, hx, hbound, h4, h5, hc, ha]
  have hmem : ∀ i, x ∈ (zoneT S Q Z j hj).toDomSeq.Ω i ↔
      S.ef x ∈ (if i ≤ j then minimalDomain S Q.P.m₁ Q.mc Z i else ∅) := fun _ => Iff.rfl
  refine le_antisymm ?_ (((zoneT S Q Z j hj).toDomSeq.mem_iff x j).1 ((hmem _).2 (by simpa using htop)))
  by_contra hlt
  have h := (hmem _).1 ((zoneT S Q Z j hj).toDomSeq.mem_sc x)
  have hn' : ¬ ((zoneT S Q Z j hj).toDomSeq.sc x ≤ j) := by omega
  simp only [hn', ↓reduceIte, Set.mem_empty_iff_false] at h

/-- **The points within `2a₀` of a set at the depth `½Ma_n` in `Z` lie in the inner domain of the chart of `Z`**, for
`1 ⩽ n`. -/
theorem zone_inner {hG : G.LieInput} (Q : PairSetting hG S) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {n j : ℕ} (hn1 : 1 ≤ n) (hj : j ≤ S.k) {Z X : Set (Tor (ellT S.L S.mT))}
    (hfar : ∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) {z₀ : Tor (ellT S.L S.mT)} (hz₀ : z₀ ∈ X)
    {z : Tor (ellT S.L S.mT)} (hz : dist z z₀ ≤ 2 * a0 S) : z ∈ zoneΩ S Q Z j hj := by
  refine mem_inner_of_deep (derivedSeq S hG Q.P Q.mc j hj Q.mc_le Z) Q.P.m₁ Q.P.R₁ Z fun w hw => ?_
  have hfw := hfar z₀ hz₀ w hw
  have ha := a0_pos S
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL1 : (1 : ℝ) ≤ S.L := by linarith only [hL3]
  obtain ⟨-, hG1, hG2⟩ := gridSide_facts S Q hM hn1
  -- `(22 + 5R₁)M₁ + 2 ≤ M`
  have hcond := Q.isMc.1.2.2.2.2.2.2.1
  rw [Q.layer_R₁, Q.layer_M₁] at hcond
  have hMr : 2 * (27 + (S.L : ℝ)) * (S.L : ℝ) ^ Q.mc ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
  have hm₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ Q.P.m₁ := one_le_pow₀ hL1
  have hmc : (S.L : ℝ) ^ Q.P.m₁ ≤ (S.L : ℝ) ^ Q.mc := pow_le_pow_right₀ hL1 Q.m₁_le
  have hR : (0 : ℝ) ≤ Q.P.R₁ := Nat.cast_nonneg _
  have hbig : (22 + 5 * (Q.P.R₁ : ℝ)) * (S.L : ℝ) ^ Q.P.m₁ + 2 ≤ (S.L : ℝ) ^ S.mM := by
    nlinarith only [hcond, hMr, hm₁, hmc, hR, hL1]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (22 + 5 * (Q.P.R₁ : ℝ)) * (S.L : ℝ) ^ Q.P.m₁ := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  rw [← hA] at hbig
  have hG0 : 0 ≤ gridSide S (S.L ^ S.mM) (n - 1) := (gridSide_pos S S.mM (n - 1)).le
  have h4 : 3 * gridSide S (S.L ^ S.mM) (n - 1) ≤ gridSide S (S.L ^ S.mM) n := by
    rw [hG1]; exact mul_le_mul_of_nonneg_right hL3 hG0
  have h5 : (A + 2) * a0 S ≤ gridSide S (S.L ^ S.mM) (n - 1) :=
    le_trans (mul_le_mul_of_nonneg_right hbig ha.le) hG2
  have h3 := dist_triangle z₀ z w
  rw [dist_comm] at hz
  change (22 + 5 * (Q.P.R₁ : ℝ)) * ((S.L : ℝ) ^ Q.P.m₁ * a0 S) < dist z w
  have e : (22 + 5 * (Q.P.R₁ : ℝ)) * ((S.L : ℝ) ^ Q.P.m₁ * a0 S) = A * a0 S := by rw [hA]; ring
  rw [e]
  nlinarith only [hfw, h3, hz, h4, h5, hA0, ha]

end RetainedSmallField
end CoreLean

end
