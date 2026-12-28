module

public import CoreLean.NearDataY
public import CoreLean.NearDataRet

@[expose] public section

/-! # `lem:near-data-differences`: the assembly

BALABAN_CORE.tex (`7b1bc7ee4571`), `lem:near-data-differences` (l. 8560–8611): "There are numbers `c_nd > 0` and
`C_nd`, which depend on `L`, `G`, and `β_d` only, with the following property. In the setting of Proposition
`prop:near-pairs`, let `α_* ≔ α₂ + Mα'₀` with `2α_* ⩽ c_nd`, let `c` be a bond of `T^{(j)}` and
`e, e' ∈ {a_je₁, …, a_je₄}` such that `B^j(c)`, `B^j(c + e)`, `B^j(c + e')`, and `B^j(c + e + e')` lie in `□^{∼4}`, and
let `B ≔ B(𝐀)`. Then `‖B(c)‖ ⩽ C_nd(a_j/a_n)α_*`, `‖B(c + e) − B(c)‖ ⩽ C_nd(a_j/a_n)²α_*`,
`‖B(c + e + e') − B(c + e) − B(c + e') + B(c)‖ ⩽ C_nd(a_j/a_n)^{2+β_d}α_*`."

The proof assembles: `B(𝐀) = F(Y_A)` (`nearB_eq_nearY`); the three bounds of `F` at the four bonds from bounds of
`Y_A` on the region of `c` (`nearF_shift_bounds`); these bounds from `eq:near-field` and `eq:cube-gauge` on the
rectangles of the straight paths (`rect_bounds`), which lie in `□^{∼4}` (`near_ball_cube4`, `region_site_dist`).
The gauge enters through its bounds on `□^{∼4}` (with the exponent `β = β_d ⩽ β_b`) and `‖𝔥‖_{∞,*}` (the numbers `γ`);
`α_* ≔ α₂ + γ`, which is `α₂ + C₁₇M(1 + 2b)α'₀` at the gauge of `prop:cube-gauge`. The geometric hypothesis is the form
of `region_in_cube4`: the first end `p` of `c` lies within `Ma_n − 7a_j` of `□^{∼3}`; then the regions of the four bonds,
the straight paths and the boxes lie in `□^{∼4}`.
* `near_data_raw`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet NearDataPsi

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The three bounds with the explicit sizes of the field** (see the module documentation). -/
theorem near_data_raw (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h₀ : ℕ) (hh : 1 ≤ h₀) :
    ∃ s₀ C : ℝ, 0 < s₀ ∧ 0 ≤ C ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), hS S = h₀ → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 ≤ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k), 1 ≤ j → j ≤ n →
      ∀ (h A : Form1 N (SequenceAverages.N0 S)), NearYHyp (G := G) Q n hn k h A → ∀ {α γ β : ℝ},
      0 ≤ α → 0 ≤ γ → 0 ≤ β → α ≤ 1 / 128 → γ ≤ 1 / 128 →
      sp S.L S.k n * sup1On S (cube0 S n k) A ≤ α →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) A ≤ α →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β A ≤ α →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) h ≤ γ →
      sp S.L S.k (n + 1) ^ 2 * holderGradOn S (cube4 S n k) (n + 1) (fun _ _ => 1) β h ≤ γ →
    ∀ (c₁ c₂ c₃ c₄ : LBond (nearT S Q n k j hj)) (μ ν : Fin 4),
      c₁.scale = j → c₂.scale = j → c₃.scale = j → c₄.scale = j →
      c₂.val.2.2 = c₁.val.2.2 → c₃.val.2.2 = c₁.val.2.2 → c₄.val.2.2 = c₁.val.2.2 →
      c₂.val.2.1 = c₁.val.2.1 + (nearT S Q n k j hj).ef ((S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j hj)) μ) →
      c₃.val.2.1 = c₁.val.2.1 + (nearT S Q n k j hj).ef ((S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j hj)) ν) →
      c₄.val.2.1 = c₁.val.2.1 + (nearT S Q n k j hj).ef ((S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j hj)) μ +
        (S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j hj)) ν) →
      (∃ z₀ ∈ cube3 S n k, dist c₁.val.2.1 z₀ + 7 * sp S.L S.k j < gridSide S (S.L ^ S.mM) n) →
      sp S.L S.k j * (9 * (α / sp S.L S.k n) + γ / sp S.L S.k (n + 1)) ≤ s₀ →
      ‖nearB Q n k j hj h A c₁‖ ≤ C * (sp S.L S.k j * (9 * (α / sp S.L S.k n) + γ / sp S.L S.k (n + 1))) ∧
      ‖nearB Q n k j hj h A c₂ - nearB Q n k j hj h A c₁‖ ≤
        C * (sp S.L S.k j * (((S.L ^ j : ℕ) : ℝ) * (18 * a0 S * (α / sp S.L S.k n ^ 2 +
          γ / sp S.L S.k (n + 1) ^ 2)))) ∧
      ‖nearB Q n k j hj h A c₄ - nearB Q n k j hj h A c₂ - nearB Q n k j hj h A c₃ + nearB Q n k j hj h A c₁‖ ≤
        C * (sp S.L S.k j ^ 2 * ((((S.L ^ j : ℕ) : ℝ) * (18 * a0 S * (α / sp S.L S.k n ^ 2 +
          γ / sp S.L S.k (n + 1) ^ 2))) * (((S.L ^ j : ℕ) : ℝ) * (18 * a0 S * (α / sp S.L S.k n ^ 2 +
          γ / sp S.L S.k (n + 1) ^ 2))))) +
        C * (sp S.L S.k j * (((S.L ^ j : ℕ) : ℝ) * (2560 * a0 S * (((S.L ^ j : ℕ) : ℝ) * (a0 S *
          (α / sp S.L S.k n ^ 2 + γ / sp S.L S.k (n + 1) ^ 2))) * (a0 S * (α / sp S.L S.k n ^ 2 +
          γ / sp S.L S.k (n + 1) ^ 2)) + 20 * (a0 S * (α / sp S.L S.k n ^ 2 *
          (((S.L ^ j : ℕ) : ℝ) / (S.L : ℝ) ^ n) ^ β + γ / sp S.L S.k (n + 1) ^ 2 *
          (((S.L ^ j : ℕ) : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ β))))) := by
  obtain ⟨s₀, C, hs₀, hC, hSB⟩ := nearF_shift_bounds G hG hGc h₀ hh
  refine ⟨s₀, C, hs₀, hC, ?_⟩
  intro S Q hSh hR₂2 hM hϱ hmT n hn k j hj hj1 hjn h A H α γ β hα hγ hβ hα1 hγ1 hA0 hA1 hA2 hh0 hh1 hh2
    c₁ c₂ c₃ c₄ μ ν hs1 hs2 hs3 hs4 hμ2 hμ3 hμ4 hp2 hp3 hp4 hgeo hDs
  rw [nearB_eq_nearY H j hj hjn]
  set m : ℕ := S.L ^ j with hmdef
  set u := unit (SequenceAverages.N0 (nearT S Q n k j hj)) μ with hu
  set u' := unit (SequenceAverages.N0 (nearT S Q n k j hj)) ν with hu'
  set Y := nearY H j hj hjn with hY
  set G' := α / sp S.L S.k n ^ 2 + γ / sp S.L S.k (n + 1) ^ 2 with hG'
  set H' := α / sp S.L S.k n ^ 2 * ((m : ℝ) / (S.L : ℝ) ^ n) ^ β +
    γ / sp S.L S.k (n + 1) ^ 2 * ((m : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ β with hH'
  set D₀ := 9 * (α / sp S.L S.k n) + γ / sp S.L S.k (n + 1) with hD₀
  set D₁ := (m : ℝ) * (18 * a0 S * G') with hD₁
  set D₂ := (m : ℝ) * (2560 * a0 S * ((m : ℝ) * (a0 S * G')) * (a0 S * G') + 20 * (a0 S * H')) with hD₂
  have ha := a0_pos S
  have haj : sp S.L S.k j = m * a0 S := by rw [WalkFamilies.sp_eq_a0 (S := S) j, hmdef]; push_cast; rfl
  have hm3 : (3 : ℝ) * a0 S ≤ sp S.L S.k j := by
    rw [haj]
    have h3 : (3 : ℝ) ≤ m := by
      have := S.three_le_L
      have h1 : S.L ≤ S.L ^ j := Nat.le_self_pow (by omega) _
      exact_mod_cast this.trans h1
    nlinarith only [h3, ha]
  have hmn : m ≤ S.L ^ n := Nat.pow_le_pow_right S.Lpos hjn
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hspn1 := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have ha0n : a0 S ≤ sp S.L S.k n := by
    have := sp_mono (S := S) (Nat.zero_le n)
    simpa [sp, SequenceAverages.a0] using this
  have ha0n1 : a0 S ≤ sp S.L S.k (n + 1) := by
    have := sp_mono (S := S) (Nat.zero_le (n + 1))
    simpa [sp, SequenceAverages.a0] using this
  have hsA : a0 S * (α / sp S.L S.k n) ≤ 1 / 128 := by
    rw [mul_div_assoc', div_le_iff₀ hspn]; nlinarith only [ha0n, hα1, hα, ha]
  have hsh : a0 S * (γ / sp S.L S.k (n + 1)) ≤ 1 / 128 := by
    rw [mul_div_assoc', div_le_iff₀ hspn1]; nlinarith only [ha0n1, hγ1, hγ, ha]
  -- the geometry: the ball of the radius `(13/2)a_j` about `p` lies in `□^{∼4}`
  obtain ⟨z₀, hz₀, hd⟩ := hgeo
  have hd' : dist c₁.val.2.1 z₀ + 13 / 2 * sp S.L S.k j < gridSide S (S.L ^ S.mM) n := by
    linarith only [hd, hspj]
  have hball : ∀ w : Tor (ellT S.L S.mT), dist w c₁.val.2.1 ≤ 13 / 2 * sp S.L S.k j → w ∈ cube4 S n k :=
    near_ball_cube4 S hn k (p := c₁.val.2.1) (r := 13 / 2 * sp S.L S.k j) hz₀ hd'
  have h40 := cube4_sub_cube0 S (by omega : n ≤ S.k) k
  have hpTL : c₁.val.2.1 ∈ (nearT S Q n k j hj).TL j := by
    have := c₁.2.2.1
    rw [show c₁.val.1 = j from hs1] at this
    exact this
  -- the region sites and their balls
  have hzball : ∀ b ∈ regionBonds (nearT S Q n k j hj) c₁.scale c₁.val.2.1 c₁.val.2.2,
      ∀ w, dist w (S.ef b.2) ≤ (3 * m + 6) * a0 S → w ∈ cube4 S n k := fun b hb w hw => by
    rw [hs1] at hb
    refine hball w ?_
    have := dist_triangle w (S.ef b.2) c₁.val.2.1
    have h1 : dist (S.ef b.2) c₁.val.2.1 ≤ 3 / 2 * sp S.L S.k j :=
      (region_site_dist (nearT S Q n k j hj) hj hpTL c₁.val.2.2 b hb).1
    have hmm : (3 * (m : ℝ) + 6) * a0 S ≤ 5 * sp S.L S.k j := by rw [haj]; nlinarith only [hm3, haj, ha]
    linarith only [this, h1, hw, hmm]
  -- the canonical points of a region site and their membership in `□₀`
  have hpt : ∀ b ∈ regionBonds (nearT S Q n k j hj) c₁.scale c₁.val.2.1 c₁.val.2.2, ∀ (i i' s : ℕ), i ≤ m → i' ≤ m →
      s ≤ 1 → S.ef (@id (Site (SequenceAverages.N0 S)) b.2 + i • unit (SequenceAverages.N0 S) μ +
        i' • unit (SequenceAverages.N0 S) ν + s • unit (SequenceAverages.N0 S) b.1) ∈ cube0 S n k :=
      fun b hb i i' s hi hi' hs => by
    have h0 := rect_dist S (@id (Site (SequenceAverages.N0 S)) b.2) μ ν b.1 b.1 i i' s 0 hs (Nat.zero_le _)
    simp only [zero_smul, add_zero] at h0
    rw [add_right_comm (@id (Site (SequenceAverages.N0 S)) b.2) (i' • unit (SequenceAverages.N0 S) ν)] at h0
    refine h40 (hzball b hb _ (h0.trans ?_))
    have h1 : (i' : ℝ) + i ≤ 2 * m := by
      have : (i : ℝ) ≤ m := by exact_mod_cast hi
      have : (i' : ℝ) ≤ m := by exact_mod_cast hi'
      linarith
    nlinarith only [h1, ha]
  have hsuppC : ∀ b ∈ regionBonds (nearT S Q n k j hj) c₁.scale c₁.val.2.1 c₁.val.2.2, ∀ (i i' : ℕ), i ≤ m →
      i' ≤ m → (b.1, b.2 + i • u + i' • u') ∈ nearSupport Q n k j hj := fun b hb i i' hi hi' => by
    have h0 := hpt b hb i i' 0 hi hi' (Nat.zero_le _)
    have h1 := hpt b hb i i' 1 hi hi' le_rfl
    rw [zero_smul, add_zero] at h0
    rw [one_smul] at h1
    exact ⟨h0, h1⟩
  have q0 : ∀ z : Site (SequenceAverages.N0 (nearT S Q n k j hj)), z + 0 • u + 0 • u' = z + 0 := fun z => by simp
  have q1 : ∀ z : Site (SequenceAverages.N0 (nearT S Q n k j hj)), z + m • u + 0 • u' = z + m • u := fun z => by
    simp
  have q2 : ∀ z : Site (SequenceAverages.N0 (nearT S Q n k j hj)), z + 0 • u + m • u' = z + m • u' := fun z => by
    simp
  have q3 : ∀ z : Site (SequenceAverages.N0 (nearT S Q n k j hj)), z + m • u + m • u' = z + (m • u + m • u') :=
    fun z => by rw [add_assoc]
  have hsupp4 : ∀ b ∈ regionBonds (nearT S Q n k j hj) c₁.scale c₁.val.2.1 c₁.val.2.2,
      (b.1, b.2 + 0) ∈ nearSupport Q n k j hj ∧ (b.1, b.2 + m • u) ∈ nearSupport Q n k j hj ∧
      (b.1, b.2 + m • u') ∈ nearSupport Q n k j hj ∧ (b.1, b.2 + (m • u + m • u')) ∈ nearSupport Q n k j hj :=
    fun b hb => by
      have s0 := hsuppC b hb 0 0 (Nat.zero_le _) (Nat.zero_le _)
      have s1 := hsuppC b hb m 0 le_rfl (Nat.zero_le _)
      have s2 := hsuppC b hb 0 m (Nat.zero_le _) le_rfl
      have s3 := hsuppC b hb m m le_rfl le_rfl
      rw [q0] at s0; rw [q1] at s1; rw [q2] at s2; rw [q3] at s3
      exact ⟨s0, s1, s2, s3⟩
  -- the bounds of `Y_A` on the region of `c₁`
  have hYb : ∀ b : nearSupport Q n k j hj,
      b.val ∈ regionBonds (nearT S Q n k j hj) c₁.scale c₁.val.2.1 c₁.val.2.2 →
      ‖extD Y (b.val.1, b.val.2 + 0)‖ ≤ D₀ ∧ ‖extD Y (b.val.1, b.val.2 + m • u)‖ ≤ D₀ ∧
      ‖extD Y (b.val.1, b.val.2 + m • u')‖ ≤ D₀ ∧ ‖extD Y (b.val.1, b.val.2 + (m • u + m • u'))‖ ≤ D₀ ∧
      ‖extD Y (b.val.1, b.val.2 + m • u) - extD Y (b.val.1, b.val.2 + 0)‖ ≤ D₁ ∧
      ‖extD Y (b.val.1, b.val.2 + (m • u + m • u')) - extD Y (b.val.1, b.val.2 + m • u')‖ ≤ D₁ ∧
      ‖extD Y (b.val.1, b.val.2 + (m • u + m • u')) - extD Y (b.val.1, b.val.2 + m • u)‖ ≤ D₁ ∧
      ‖extD Y (b.val.1, b.val.2 + (m • u + m • u')) - extD Y (b.val.1, b.val.2 + m • u) -
        extD Y (b.val.1, b.val.2 + m • u') + extD Y (b.val.1, b.val.2 + 0)‖ ≤ D₂ := fun b hb => by
    obtain ⟨r0, r1, r1', r2⟩ := rect_bounds S hn k A h b.val.1 μ ν m hmn (@id (Site (SequenceAverages.N0 S)) b.val.2)
      (hzball b.val hb) hα hγ hβ hA0 hA1 hA2 hh0 hh1 hh2 hsA hsh
    obtain ⟨s0, s1, s2, s3⟩ := hsupp4 b.val hb
    rw [extD_nearY H j hj hjn b.val.1 _ s0, extD_nearY H j hj hjn b.val.1 _ s1,
      extD_nearY H j hj hjn b.val.1 _ s2, extD_nearY H j hj hjn b.val.1 _ s3]
    -- the bounds of the rectangle at the canonical points
    have a0' := r0 0 (Nat.zero_le _) 0 (Nat.zero_le _)
    have a1' := r0 m le_rfl 0 (Nat.zero_le _)
    have a2' := r0 0 (Nat.zero_le _) m le_rfl
    have a3' := r0 m le_rfl m le_rfl
    have d0' := r1 0 (Nat.zero_le _)
    have d1' := r1 m le_rfl
    simp only [zero_smul, add_zero] at a0' a1' a2' d0'
    rw [add_right_comm] at a3' d1'
    simp only [add_zero]
    refine ⟨a0', a1', a2', ?_, d0', ?_, ?_, ?_⟩
    · rw [← add_assoc]; exact a3'
    · rw [← add_assoc]; exact d1'
    · rw [← add_assoc]; exact r1'
    · rw [← add_assoc]; exact r2
  -- the retained bonds and the support of the translates of the region
  have hTL1 : (nearT S Q n k j hj).ef (m • u) ∈ (nearT S Q n k j hj).TL j := ef_mul_unit_mem_TL (nearT S Q n k j hj) hj μ
  have hTL2 : (nearT S Q n k j hj).ef (m • u') ∈ (nearT S Q n k j hj).TL j := ef_mul_unit_mem_TL (nearT S Q n k j hj) hj ν
  have e0 : (nearT S Q n k j hj).ef (0 : Site (SequenceAverages.N0 (nearT S Q n k j hj))) = 0 := by funext ν; simp [SeqDom.ef, emb]
  have hd1 : dist (c₁.val.2.1 + (nearT S Q n k j hj).ef (m • u)) c₁.val.2.1 ≤ sp S.L S.k j := by
    refine (dist_self_add_left _ _).le.trans ?_
    rw [haj]
    have h1 := dist_ef_add_nsmul (nearT S Q n k j hj) 0 μ m
    rw [zero_add, e0, dist_zero_right] at h1
    exact h1
  have hd2 : dist (c₁.val.2.1 + (nearT S Q n k j hj).ef (m • u')) c₁.val.2.1 ≤ sp S.L S.k j := by
    refine (dist_self_add_left _ _).le.trans ?_
    rw [haj]
    have h1 := dist_ef_add_nsmul (nearT S Q n k j hj) 0 ν m
    rw [zero_add, e0, dist_zero_right] at h1
    exact h1
  have hd3 : dist (c₁.val.2.1 + (nearT S Q n k j hj).ef (m • u + m • u')) c₁.val.2.1 ≤ 2 * sp S.L S.k j := by
    refine (dist_self_add_left _ _).le.trans ?_
    have e : (nearT S Q n k j hj).ef (m • u + m • u') = (nearT S Q n k j hj).ef (m • u) + (nearT S Q n k j hj).ef (m • u') :=
      Lattices.emb_add (nearT S Q n k j hj).Lpos (N0_eq (nearT S Q n k j hj)) _ _
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have g1 : ‖(nearT S Q n k j hj).ef (m • u)‖ ≤ sp S.L S.k j := (dist_self_add_left _ _).symm.le.trans hd1
    have g2 : ‖(nearT S Q n k j hj).ef (m • u')‖ ≤ sp S.L S.k j := (dist_self_add_left _ _).symm.le.trans hd2
    linarith only [g1, g2]
  have hret1 : ∀ c : LBond (nearT S Q n k j hj), dist c.val.2.1 c₁.val.2.1 ≤ 2 * sp S.L S.k j → c.scale = j →
      c ∈ retainedLayerBonds (nearT S Q n k j hj)
        (SeqDom.ef (nearT S Q n k j hj) '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) := fun c hc hsc => by
    have hb : dist ((nearT S Q n k j hj).bend c.scale c.val.2.1 c.val.2.2) c.val.2.1 ≤ sp S.L S.k j := by
      rw [dist_comm]
      have := Lattices.SeqDom.dist_bend (nearT S Q n k j hj) c.scale c.val.2.1 c.val.2.2
      refine this.trans (le_of_eq ?_)
      rw [hsc]
      rfl
    have hb2 : dist ((nearT S Q n k j hj).bend c.scale c.val.2.1 c.val.2.2) c₁.val.2.1 ≤ 13 / 2 * sp S.L S.k j := by
      linarith only [dist_triangle ((nearT S Q n k j hj).bend c.scale c.val.2.1 c.val.2.2) c.val.2.1 c₁.val.2.1, hb, hc, hspj]
    have hc2 : dist c.val.2.1 c₁.val.2.1 ≤ 13 / 2 * sp S.L S.k j := by linarith only [hc, hspj]
    exact mem_retained_of (nearT S Q n k j hj) c (h40 (hball _ hc2)) (h40 (hball _ hb2))
  have hret : ∀ c ∈ ({c₁, c₂, c₃, c₄} : Set (LBond (nearT S Q n k j hj))),
      c ∈ retainedLayerBonds (nearT S Q n k j hj)
        (SeqDom.ef (nearT S Q n k j hj) '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) := by
    intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact hret1 _ (by rw [dist_self]; positivity) hs1
    · exact hret1 _ (by rw [hp2]; linarith only [hd1, hspj]) hs2
    · exact hret1 _ (by rw [hp3]; linarith only [hd2, hspj]) hs3
    · exact hret1 _ (by rw [hp4]; exact hd3) hs4
  have hreg : ∀ ρ z, (ρ, z) ∈ regionBonds (nearT S Q n k j hj) c₁.scale c₁.val.2.1 c₁.val.2.2 →
      (ρ, z) ∈ nearSupport Q n k j hj ∧ (ρ, z + m • u) ∈ nearSupport Q n k j hj ∧
        (ρ, z + m • u') ∈ nearSupport Q n k j hj ∧ (ρ, z + (m • u + m • u')) ∈ nearSupport Q n k j hj :=
    fun ρ z hz => by
      obtain ⟨s0, s1, s2, s3⟩ := hsupp4 (ρ, z) hz
      rw [add_zero] at s0
      exact ⟨s0, s1, s2, s3⟩
  have hsc1 : 1 ≤ c₁.scale := by rw [hs1]; exact hj1
  have hTL : ∀ t : Site (SequenceAverages.N0 S), S.ef t ∈ S.TL j →
      (nearT S Q n k j hj).ef (-t) ∈ (nearT S Q n k j hj).TL c₁.scale := fun t ht => by
    rw [hs1]; exact ef_neg_mem_TL S ht
  have key := hSB S Q hSh hR₂2 hM hϱ hmT n hn k j hj c₁ c₂ c₃ c₄ (m • u) (m • u') hsc1 (hs2.trans hs1.symm)
    (hs3.trans hs1.symm) (hs4.trans hs1.symm) hμ2 hμ3 hμ4 (hTL _ hTL1) (hTL _ hTL2)
    (hTL _ (ef_add_mem_TL S hTL1 hTL2)) hp2 hp3 hp4 hret hreg Y (D₀ := D₀) (D₁ := D₁) (D₁' := D₁) (D₂ := D₂)
    (by positivity) (by positivity) (by positivity) (by positivity) hDs hYb
  exact key

end RetainedSmallField
end CoreLean

end
