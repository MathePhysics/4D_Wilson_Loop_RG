module

public import CoreLean.LALayerPot

@[expose] public section

/-! # The numbers of the pairs in the layers

BALABAN_CORE.tex, `prop:localised-action`(vi): "the following holds with the number
`c_ly ≔ c''_loc min{𝗆, γ, c'_Γ}/M²`". The conditions `LayerNums` on the size `c` of the pairs in the layers hold for
`Mc ≤ c_l min{𝗆, γ, c'_Γ}`, for radii `α₀`, `α₁ ≥ c` of the pairs of the step with `M(α₀ + α₁) ≤ c_l min{γ, c'_Γ}`, and for
`m_w` above a threshold.
* `exists_layerNums`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The conditions on the size of the pairs in the layers hold** (see the module documentation). -/
theorem exists_layerNums (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ mw₀ : ℕ, ∀ cs : ℝ, 0 < cs → ∃ cl : ℝ, 0 < cl ∧ ∀ (S : SeqDom) (Q : PairSetting hG S) (mw RW : ℕ) (mm γ cΓ α₀ α₁ c : ℝ),
      S.L = R₀.L → mw₀ ≤ mw → (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁ ≤ 3 * (S.L : ℝ) ^ S.mM →
      (2 * RW + 22) * (S.L : ℝ) * (S.L : ℝ) ^ mw ≤ 3 * (S.L : ℝ) ^ S.mM →
      0 < mm → 0 < γ → γ ≤ 1 → 0 < cΓ → cΓ ≤ 1 → 0 < c → c ≤ α₀ → c ≤ α₁ →
      (S.L : ℝ) ^ S.mM * c ≤ cl * min mm (min γ cΓ) → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cl * min γ cΓ →
      LayerNums hG hGc hconn R₀ hR₀ P₀ hP₀ S Q mw RW cs mm γ cΓ α₀ α₁ c := by
  obtain ⟨hct, hv5, hvB, -⟩ := layer_hall_named G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨hdl, hCdl, hc5, hB2, hCj, -⟩ :=
    LAc.choose6' (crit_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀) rfl rfl rfl rfl rfl rfl
  change 0 < LAc.cpdl G hG hGc hconn R₀ hR₀ P₀ hP₀ at hdl
  change 0 < LAc.cpCdl G hG hGc hconn R₀ hR₀ P₀ hP₀ at hCdl
  change 0 < LAc.cpc5 G hG hGc hconn R₀ hR₀ P₀ hP₀ at hc5
  change 0 < LAc.cpB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ at hB2
  change 0 < LAc.cpCj G hG hGc hconn R₀ hR₀ P₀ hP₀ at hCj
  refine ⟨6 * R₀.L * (21 * R₀.L) * R₀.L ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀ +
    ⌈LAc.cpϱs G hG hGc hconn R₀ hR₀ P₀ hP₀⌉₊, fun cs hcs => ?_⟩
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  have ev : ∀ X t : ℝ, 0 < t → ∀ᶠ c in 𝓝[>] (0 : ℝ), X * c ≤ t := fun X t ht =>
    ((show Continuous fun c : ℝ => X * c by fun_prop).continuousAt.eventually_lt (x₀ := 0) continuousAt_const
      (by simpa using ht)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le
  generalize hvm : LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀ = vm
  generalize hE1 : LAc.lct G hG hGc hconn R₀ hR₀ P₀ hP₀ = ct at hct
  generalize hE2 : LAc.vqc5 G hG hGc hconn R₀ hR₀ P₀ hP₀ = v5 at hv5
  generalize hE3 : LAc.vqB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ = vB at hvB
  generalize hE4 : LAc.cpdl G hG hGc hconn R₀ hR₀ P₀ hP₀ = dl at hdl
  generalize hE5 : LAc.cpCdl G hG hGc hconn R₀ hR₀ P₀ hP₀ = Cd at hCdl
  generalize hE6 : LAc.cpc5 G hG hGc hconn R₀ hR₀ P₀ hP₀ = c5 at hc5
  generalize hE7 : LAc.cpB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ = B2 at hB2
  generalize hE8 : LAc.cpCj G hG hGc hconn R₀ hR₀ P₀ hP₀ = Cj at hCj
  generalize hE9 : LAc.cpϱs G hG hGc hconn R₀ hR₀ P₀ hP₀ = ϱs
  obtain ⟨cl, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, hcl⟩ :=
    ((ev 1 _ hcs).and ((ev 2 _ hct).and ((ev (3 * (R₀.L : ℝ) ^ (3 : ℕ)) _ hv5).and
    ((ev (2 * (R₀.L : ℝ) ^ (2 : ℕ) * vB * 3 * (R₀.L : ℝ) ^ (3 : ℕ) + (R₀.L : ℝ) ^ (2 : ℕ)) (1 / 2) one_half_pos).and
    ((ev (16 * (R₀.L : ℝ) ^ (3 : ℕ)) (1 / 2) one_half_pos).and ((ev 1 _ hdl).and ((ev (3 * Cd) _ hc5).and
    ((ev (16 * (R₀.L : ℝ) ^ (3 : ℕ) * Cd) (1 / 2) one_half_pos).and
    ((ev (2 * (R₀.L : ℝ) ^ (2 : ℕ) * B2 * 3 * Cd + (R₀.L : ℝ) ^ (2 : ℕ) * Cd) (1 / 2) one_half_pos).and
    ((ev (Cj * (R₀.L : ℝ) ^ 3) (1 / 2) one_half_pos).and self_mem_nhdsWithin)))))))))).exists
  have hcl0 : 0 < cl := hcl
  refine ⟨cl, hcl0, ?_⟩
  intro S Q mw RW mm γ cΓ α₀ α₁ c hSL hmw hw hw' hmm hγ hγ1 hcΓ hcΓ1 hc hcα₀ hcα₁ hMc hMα
  have hLr : (S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL]
  have hmwL : mw < S.L ^ mw := Nat.lt_pow_self (by have := S.three_le_L; omega)
  have hm1 : 6 * S.L * (21 * S.L) * S.L ^ vm ≤ S.L ^ mw := by rw [hSL] at hmwL ⊢; omega
  have hvw : 2 * (S.L : ℝ) ^ vm ≤ 2 * (S.L : ℝ) * (S.L : ℝ) ^ mw := by
    have h1 : S.L ^ vm ≤ S.L * S.L ^ mw := by
      have h2 : S.L ^ vm ≤ 6 * S.L * (21 * S.L) * S.L ^ vm :=
        Nat.le_mul_of_pos_left _ (by have := S.Lpos; positivity)
      exact (h2.trans hm1).trans (Nat.le_mul_of_pos_left _ S.Lpos)
    have h3 : (S.L : ℝ) ^ vm ≤ (S.L : ℝ) * (S.L : ℝ) ^ mw := by exact_mod_cast h1
    linarith only [h3]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  obtain ⟨w, hwE⟩ : ∃ w : ℝ, w = (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁ := ⟨_, rfl⟩
  obtain ⟨w', hwE'⟩ : ∃ w' : ℝ, w' = (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ vm := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hw0 : 0 ≤ w := by rw [hwE]; positivity
  have hw0' : 0 ≤ w' := by rw [hwE']; positivity
  have hw3 : w' ≤ 3 * M := by rw [hwE', hM]; linarith only [hvw, hw']
  rw [← hM] at hMc hMα
  rw [← hwE, ← hM] at hw
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  -- the sizes `z = Mc` and `y = M(α₀ + α₁)`
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = M * c := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = M * (α₀ + α₁) := ⟨_, rfl⟩
  have hα0 : 0 < α₀ := hc.trans_le hcα₀
  have hα1 : 0 < α₁ := hc.trans_le hcα₁
  rw [← hz] at hMc
  rw [← hy] at hMα
  have hzm : z ≤ cl * mm := hMc.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hcl0.le)
  have hzγ : z ≤ cl * γ :=
    hMc.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hcl0.le)
  have hzΓ : z ≤ cl * cΓ :=
    hMc.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hcl0.le)
  have hyγ : y ≤ cl * γ := hMα.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hcl0.le)
  have hyΓ : y ≤ cl * cΓ := hMα.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hcl0.le)
  have hz1 : z ≤ cl := hzγ.trans (mul_le_of_le_one_right hcl0.le hγ1)
  have hy1 : y ≤ cl := hyγ.trans (mul_le_of_le_one_right hcl0.le hγ1)
  have hcz : c ≤ z := by rw [hz]; exact le_mul_of_one_le_left hc.le hM1
  have hsy : α₀ + α₁ ≤ y := by rw [hy]; exact le_mul_of_one_le_left (by positivity) hM1
  have half : ∀ {X x v : ℝ}, 0 < v → 0 ≤ X → x ≤ cl * v → X * cl ≤ 1 / 2 → X * x < v := fun {X x v} hv hX hx h => by
    have h1 := mul_le_mul_of_nonneg_left hx hX
    have h2 := mul_le_mul_of_nonneg_right h hv.le
    linarith only [h1, h2, hv]
  have hwz : w' * c ≤ 3 * z := by
    rw [hz]
    have h1 := mul_le_mul_of_nonneg_right hw3 hc.le
    linarith only [h1]
  have hwy : w * (α₀ + α₁) ≤ 3 * y := by
    rw [hy]
    have h1 := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ α₀ + α₁)
    linarith only [h1]
  refine ⟨hc, ?_, hcα₀, hcα₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hM, ← hz]
    have := mul_le_mul_of_nonneg_right e0 hmm.le
    linarith only [this, hzm]
  · rw [← hM, hE1, mul_add, ← hz]; linarith only [hz1, e1]
  · rw [hvm, ← hwE', hE2, hLr]
    have h1 := mul_le_mul_of_nonneg_left (hwz.trans (mul_le_mul_of_nonneg_left hz1 (by norm_num)))
      (by positivity : (0 : ℝ) ≤ (R₀.L : ℝ) ^ (3 : ℕ))
    linarith only [h1, e2]
  · rw [hvm, ← hwE', hE3, hLr]
    have h1 := mul_le_mul_of_nonneg_left hwz
      (by positivity : (0 : ℝ) ≤ 2 * (R₀.L : ℝ) ^ (2 : ℕ) * vB * (R₀.L : ℝ) ^ (3 : ℕ))
    have h2 := mul_le_mul_of_nonneg_left hcz (by positivity : (0 : ℝ) ≤ (R₀.L : ℝ) ^ (2 : ℕ))
    have h3 := half hcΓ (by positivity) hzΓ e3
    linarith only [h1, h2, h3]
  · rw [hLr]; exact half hγ (by positivity) (hcz.trans hzγ) e4
  · rw [hvm]; exact hm1
  · rw [hE9]
    have h1 : ⌈ϱs⌉₊ ≤ S.L ^ mw := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  · rw [← hM, ← hy, hE4]; linarith only [hy1, e5]
  · rw [← hwE, hE5, hE6]
    have h1 := mul_le_mul_of_nonneg_left (hwy.trans (mul_le_mul_of_nonneg_left hy1 (by norm_num))) hCdl.le
    linarith only [h1, e6]
  · rw [hE5, hLr]; exact half hγ (by positivity) (hsy.trans hyγ) e7
  · rw [← hwE, hE5, hE7, hLr]
    have h1 := mul_le_mul_of_nonneg_left hwy (by positivity : (0 : ℝ) ≤ 2 * (R₀.L : ℝ) ^ (2 : ℕ) * B2 * Cd)
    have h2 := mul_le_mul_of_nonneg_left (show α₁ ≤ y by linarith only [hsy, hα0])
      (by positivity : (0 : ℝ) ≤ (R₀.L : ℝ) ^ (2 : ℕ) * Cd)
    have h3 := half hcΓ (by positivity) hyΓ e8
    linarith only [h1, h2, h3]
  · rw [hE8, hLr]; exact half hγ (by positivity) (hsy.trans hyγ) e9

end RetainedUnit
end CoreLean

end
