module

public import CoreLean.NestedBoxes7
public import CoreLean.NestedBoxes9

@[expose] public section

/-! # `lem:nested-boxes`(ii): `𝖥̃^{Z'} = 𝖥̃^Z ∘ 𝓡` on a convex open set

BALABAN_CORE.tex (`959793639893`), proof of `lem:nested-boxes`(ii): "Let `𝒫` be the set of the `B` with `‖B‖_∞ < 2r_o`,
`σ(B) < c_{nb}`, `C_{nb}σ(B) < r_Z`, and `‖B(c)‖ < 2r` on `N_Z`, a convex open set, `σ` being a seminorm. … So `𝖥̃^{Z'}` is
holomorphic on `𝒫` … and `B ↦ 𝖥̃^Z(𝓡(B))` is holomorphic on `𝒫` … The two holomorphic functions agree at the real points of
the convex open set `𝒫`; hence they agree on `𝒫`, by Lemma `lem:real-points`(i)."

The set is `𝒫 = {‖B‖ < r_D, σ(B) < c_D·min{α₀, α₁}, σ(B) < s₁, σ(B) < s₂r_Z, σ(B) < s₃·min{α₀, α₁}}`, convex and open
(`nearSigma_convex`, `nearSigma_continuous`), with `r_D ⩽ ½C_dε_*`: the conditions of `nested_real` at its real points,
of the holomorphy of `𝖥̃^{Z'}` on the set of `prop:near-derivatives`(iv) under the condition `C_Me^{−½δ₆M} ⩽ min{α₀, α₁}`
on `M` (`‖B‖_{∞,N_X} ⩽ σ(B)`, since `X ⊂ Z ⊂ Z⁺`), and of the holomorphy of `B ↦ 𝖥̃^Z(𝓡(B))` (`nestR_analyticAt`, with
`a_j‖𝓗(B)‖ ⩽ (|C_𝓗| + 1)σ_max` near `Z`, `tau_of_sigma`, and `‖𝓡(B)‖ ⩽ C_nτ` inside the polydisc of `𝖥̃^Z`). The core's
condition `‖B(c)‖ < 2r` on `N_Z` is here `σ(B) < c_D·min{α₀, α₁}`, a bound on the same bonds together with the term
`e^{−(δ/2)·½Ma_n/a_j}‖B‖_∞` of `σ`; no global smallness in `min{α₀, α₁}` is required.
As in the core, the two boxes have their own scales `j ⩽ m ⩽ n`: the set `X` of the term lies at the depth `½Ma_m` in
`Z`, and `Z` at the depth `½Ma_n + 2a_j` in `Z'`, the scale of `σ`.
`nested_i` is (i) in the form of the core: `‖𝓡(B)‖_∞ ⩽ C_nbσ(B)` for `σ(B) < c_nb`, `‖B‖_∞ ⩽ r_g`.
* `restrictBonds_comb`, `nearSigma_convex`, `nearSigma_continuous`, `norm_projL_le`, `nested_ii`, `nested_i`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet Logarithm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `restrictBonds` is linear. -/
lemma restrictBonds_comb {T : SeqDom} {V : Type*} [AddCommGroup V] [Module ℝ V] (Nb : Set (LBond T))
    (u v : LBond T → V) (a b : ℝ) :
    restrictBonds Nb (a • u + b • v) = a • restrictBonds Nb u + b • restrictBonds Nb v := by
  classical
  funext c
  unfold restrictBonds
  by_cases h : c ∈ Nb <;> simp [h]

/-- **`σ` is convex.** -/
lemma nearSigma_convex {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z' : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))) (n : ℕ) (δ : ℝ)
    (B₁ B₂ : LBond (zoneT S Q Z' j hj) → G.lieCSubmodule hG) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    nearSigma Q Z' hj Z n δ (a • B₁ + b • B₂) ≤ a * nearSigma Q Z' hj Z n δ B₁ + b * nearSigma Q Z' hj Z n δ B₂ := by
  unfold nearSigma
  rw [restrictBonds_comb]
  have h1 := norm_add_le (a • restrictBonds (nearBonds (zoneT S Q Z' j hj) (zPlus S Z j)
    (gridSide S (S.L ^ S.mM) n / 2)) B₁) (b • restrictBonds (nearBonds (zoneT S Q Z' j hj) (zPlus S Z j)
    (gridSide S (S.L ^ S.mM) n / 2)) B₂)
  have h2 := norm_add_le (a • B₁) (b • B₂)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h1 h2
  have he := Real.exp_pos (-(δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j))
  nlinarith only [h1, h2, he]

/-- **`σ` is continuous.** -/
lemma nearSigma_continuous {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z' : Set (Tor (ellT S.L S.mT)))
    {j : ℕ} (hj : j ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))) (n : ℕ) (δ : ℝ) :
    Continuous (nearSigma Q Z' hj Z n δ) := by
  classical
  unfold nearSigma
  have hR : Continuous (fun B : LBond (zoneT S Q Z' j hj) → G.lieCSubmodule hG =>
      restrictBonds (nearBonds (zoneT S Q Z' j hj) (zPlus S Z j) (gridSide S (S.L ^ S.mM) n / 2)) B) := by
    refine continuous_pi fun c => ?_
    unfold restrictBonds
    by_cases h : c ∈ nearBonds (zoneT S Q Z' j hj) (zPlus S Z j) (gridSide S (S.L ^ S.mM) n / 2)
    · simp only [h, ↓reduceIte]; exact continuous_apply c
    · simp only [h, ↓reduceIte]; exact continuous_const
  exact hR.norm.add (continuous_const.mul continuous_norm)

omit [NeZero N] in
/-- `‖projL Y‖ ⩽ ‖lieCProj‖·‖Y‖`. -/
lemma norm_projL_le (hG : G.LieInput) {ι : Type*} [Fintype ι] (Y : ι → Mat) :
    ‖projL hG Y‖ ≤ ‖lieCProj hG‖ * ‖Y‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    ((lieCProj hG).le_opNorm (Y i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm Y i) (norm_nonneg _))

open Classical in
/-- **`lem:nested-boxes`(ii)**: `𝖥̃^{Z'}(B) = 𝖥̃^Z(𝓡(B))` on the convex open set `𝒫` (see the module documentation). -/
theorem nested_ii (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a cq rB rD cD s₁ s₂ s₃ CM : ℝ, 0 < a ∧ 0 < cq ∧ 0 < rB ∧ 0 < rD ∧ 0 < cD ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < s₃ ∧
    0 < CM ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ} (_ : j ≤ m) (_ : m ≤ n)
      {Z Z' : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z → IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z' →
      (∀ z ∈ Z, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 + 2 * sp S.L S.k j ≤ dist z w) →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) (c' : ZoneChart S Q Z' j (hjn.trans hnk))
      {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ rZ : ℝ, 0 < rZ → rZ ≤ rB → rZ ≤ cq * min α₀ α₁ →
    ∀ B : LBond (zoneT S Q Z' j (hjn.trans hnk)) → G.lieCSubmodule hG,
      ‖B‖ < rD → nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B < cD * min α₀ α₁ →
      nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B < s₁ → nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B < s₂ * rZ →
      nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B < s₃ * min α₀ α₁ →
      nearTerm c' T.E X z B = nearTerm c T.E X z (projL hG (nestR c' Z (dataL hG _ B))) := by
  classical
  obtain ⟨aR, cσ, Knb, rBR, r₁, cqR, haR, hcσ, hKnb, hrBR, hr₁, hcqR, hNRl⟩ :=
    nested_real G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, -, hc₂₀, hC₂₀, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cA, rgA, hcA, hrgA, hNA⟩ := nestR_analyticAt G hG hGc R₀ P₀ hP₀
  obtain ⟨cN, Cn, rgN, hcN, hCn, hrgN, hNB⟩ := nestR_bound G hG hGc R₀ P₀ hP₀
  have hCd := P₀.one_le_C_d
  have hCd' := P₀.C_d'_pos
  have haV1' := P₀.aV1'_pos
  set CH := nearCH0 R₀.L P₀ with hCHdef
  set Pn := ‖lieCProj hG‖ with hPndef
  have hPn : 0 ≤ Pn := norm_nonneg _
  have hCH1 : 0 < |CH| + 1 := by positivity
  have hrD : 0 < min r₁ (min (min rgA rgN) (P₀.C_d * (P₀.aV1' / P₀.C_d') / 2)) :=
    lt_min hr₁ (lt_min (lt_min hrgA hrgN) (div_pos (mul_pos (by linarith) (div_pos haV1' hCd')) two_pos))
  have hcD : 0 < min cqR c₂₀ := lt_min hcqR hc₂₀
  refine ⟨min aR a₆, cqR, rBR, min r₁ (min (min rgA rgN) (P₀.C_d * (P₀.aV1' / P₀.C_d') / 2)), min cqR c₂₀,
    min cσ (min cA cN) / (|CH| + 1), 1 / (Knb + 1), c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)), C₂₀,
    lt_min haR ha₆, hcqR, hrBR, hrD, hcD, by positivity, by positivity, by positivity, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn m hjm hmn Z Z' hZ hZ' hfarZ c c' X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a
    T z hz hMc rZ hrZ hrB hrc B₀ hB₀1 hB₀2 hσ₀1 hσ₀2 hσ₀3
  have hj : j ≤ S.k := hjn.trans hnk
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hCdQ : Q.P.C_d * cubeEps S Q = P₀.C_d * (P₀.aV1' / P₀.C_d') := by
    unfold cubeEps
    rw [hSame.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.2.2.1]
  -- the set `𝒫`
  set σ := nearSigma Q Z' hj Z n P₀.δ with hσdef
  set D : Set (LBond (zoneT S Q Z' j hj) → G.lieCSubmodule hG) :=
    {B | ‖B‖ < min r₁ (min (min rgA rgN) (P₀.C_d * (P₀.aV1' / P₀.C_d') / 2))} ∩
      {B | σ B < min cqR c₂₀ * min α₀ α₁} ∩ {B | σ B < min cσ (min cA cN) / (|CH| + 1)} ∩
      {B | σ B < 1 / (Knb + 1) * rZ} ∩ {B | σ B < c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁}
    with hDdef
  have hσc := nearSigma_continuous Q Z' hj Z n P₀.δ
  have hDo : IsOpen D :=
    ((((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt hσc continuous_const)).inter
      (isOpen_lt hσc continuous_const)).inter (isOpen_lt hσc continuous_const)).inter (isOpen_lt hσc continuous_const)
  have hσ0 : ∀ B, 0 ≤ σ B := fun B => by rw [hσdef]; unfold nearSigma; positivity
  have hDc : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    obtain ⟨⟨⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩, hx5⟩ := hx
    obtain ⟨⟨⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩, hy5⟩ := hy
    have hn : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hs := nearSigma_convex Q Z' hj Z n P₀.δ x y ha hb
    have k : ∀ (u v w : ℝ), u < w → v < w → a * u + b * v < w := fun u v w hu hv => by
      rcases eq_or_lt_of_le ha with h0 | hapos
      · subst h0; rw [zero_add] at hab; subst hab; linarith only [hv]
      · have e1 := mul_lt_mul_of_pos_left hu hapos
        have e2 := mul_le_mul_of_nonneg_left hv.le hb
        have e3 : a * w + b * w = w := by rw [← add_mul, hab, one_mul]
        linarith only [e1, e2, e3]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact lt_of_le_of_lt hn (k _ _ _ hx1 hy1)
    · exact lt_of_le_of_lt hs (k _ _ _ hx2 hy2)
    · exact lt_of_le_of_lt hs (k _ _ _ hx3 hy3)
    · exact lt_of_le_of_lt hs (k _ _ _ hx4 hy4)
    · exact lt_of_le_of_lt hs (k _ _ _ hx5 hy5)
  have hB₀D : B₀ ∈ D := ⟨⟨⟨⟨hB₀1, hB₀2⟩, hσ₀1⟩, hσ₀2⟩, hσ₀3⟩
  have hs1 : 0 < min cσ (min cA cN) / (|CH| + 1) := by positivity
  have hs2 : 0 < 1 / (Knb + 1) * rZ := by positivity
  have hs3 : 0 < c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁ := by positivity
  -- the facts at a point of `𝒫`
  have hfarZ' : ∀ z ∈ Z, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w := fun z hz' w hw => by
    have := hfarZ z hz' w hw; have := Lattices.sp_pos (k := S.k) S.Lpos j; linarith
  have hZZ : Z ⊆ Z' := fun z hz' => by
    by_contra hzn
    have h1 := hfarZ z hz' z hzn
    rw [dist_self] at h1
    have := gridSide_pos S S.mM n
    have := Lattices.sp_pos (k := S.k) S.Lpos j
    linarith
  have hZtop := top_of_deep S Q hM hnk hj1 hjn hfarZ'
  have hXZ0 : X ⊆ Z := fun x hx => by
    by_contra hxn
    have h1 := hfarX x hx x hxn
    rw [dist_self] at h1
    have := gridSide_pos S S.mM m
    linarith
  have hfarX' : ∀ z ∈ X, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w := fun z' hz' w hw =>
    hfarZ' z' (hXZ0 hz') w hw
  have hα₀6 : α₀ ≤ a₆ := hα₀a.trans (min_le_right _ _)
  have hα₁6 : α₁ ≤ a₆ := hα₁a.trans (min_le_right _ _)
  obtain ⟨-, -, htermsZ'⟩ := hND S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ' c'
  obtain ⟨-, -, -, -, -, -, -, hiv'⟩ := htermsZ' hXl hfarX' hα₀ hα₁ hα₀6 hα₁6 T z hz
  obtain ⟨-, -, htermsZ⟩ := hND S Q hSL hSame hϱ hM hβd (hmn.trans hnk) hj1 hjm hZ c
  obtain ⟨-, -, hAnZ, -⟩ := htermsZ hXl hfarX hα₀ hα₁ hα₀6 hα₁6 T z hz
  have hRHS : ∀ B ∈ D, AnalyticAt ℂ (fun B' => nearTerm c T.E X z (projL hG (nestR c' Z (dataL hG _ B')))) B := by
    intro B hB
    obtain ⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hB4⟩, hB5⟩ := hB
    have hBd : ‖dataL hG _ B‖ = ‖B‖ := norm_dataL hG _ B
    have hBC : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by
      rw [hBd, hCdQ]
      have hB1' : ‖B‖ < min r₁ (min (min rgA rgN) (P₀.C_d * (P₀.aV1' / P₀.C_d') / 2)) := hB1
      have := hB1'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h0 : 0 < P₀.C_d * (P₀.aV1' / P₀.C_d') := mul_pos (by linarith) (div_pos haV1' hCd')
      linarith only [this, h0]
    set τ := (|CH| + 1) * min (min cσ (min cA cN) / (|CH| + 1))
      (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁) with hτdef
    have hτ : 0 < τ := by rw [hτdef]; exact mul_pos hCH1 (lt_min (by positivity) (by positivity))
    have hτA : τ ≤ cA := by
      rw [hτdef]
      have := mul_le_mul_of_nonneg_left (min_le_left (min cσ (min cA cN) / (|CH| + 1))
        (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁)) hCH1.le
      rw [mul_div_cancel₀ _ hCH1.ne'] at this
      exact this.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hτN : τ ≤ cN := by
      rw [hτdef]
      have := mul_le_mul_of_nonneg_left (min_le_left (min cσ (min cA cN) / (|CH| + 1))
        (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁)) hCH1.le
      rw [mul_div_cancel₀ _ hCH1.ne'] at this
      exact this.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hσB : σ B ≤ min (min cσ (min cA cN) / (|CH| + 1)) (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁) :=
      le_min hB3.le hB5.le
    have hH : ∀ μ y, (∃ z ∈ Z, dist (S.ef y) z ≤ sp S.L S.k j) →
        sp S.L S.k j * ‖zoneH c' (dataL hG _ B) μ y‖ ≤ τ := fun μ y hy => by
      have h1 := tau_of_sigma G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ' hfarZ c' B
        (by rw [← hBd]; exact hBC) μ y hy
      have h2 : CH * σ B ≤ τ := by
        have h3 : CH * σ B ≤ |CH| * σ B := mul_le_mul_of_nonneg_right (le_abs_self CH) (hσ0 B)
        have h4 : |CH| * σ B ≤ (|CH| + 1) * σ B := mul_le_mul_of_nonneg_right (by linarith) (hσ0 B)
        have h5 := mul_le_mul_of_nonneg_left hσB hCH1.le
        rw [hτdef]; linarith only [h3, h4, h5]
      exact h1.trans h2
    have hrgA' : ‖dataL hG _ B‖ ≤ rgA := by
      rw [hBd]; exact hB1.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hrgN' : ‖dataL hG _ B‖ ≤ rgN := by
      rw [hBd]; exact hB1.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hlC : ∀ cb, dataL hG _ B cb ∈ G.lieC := fun cb => (B cb).2
    -- `𝓡` is holomorphic
    have hRan : AnalyticAt ℂ (fun B' => nestR c' Z (dataL hG _ B')) B := by
      rw [analyticAt_pi_iff]
      intro cb
      exact (hNA S Q hSL hSame hϱ hM hj1 hj hZ hZ' hZtop c' (dataL hG _ B) hBC hrgA' hlC τ hτ hτA hH
        cb).comp_of_eq ((dataL hG _).analyticAt B) rfl
    -- the norm of `projL 𝓡(B)`
    have hRn : ‖projL hG (nestR c' Z (dataL hG _ B))‖ < 2 * c₂₀ * min α₀ α₁ := by
      have h1 := norm_projL_le hG (nestR c' Z (dataL hG _ B))
      have h2 : ‖nestR c' Z (dataL hG _ B)‖ ≤ Cn * τ :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun cb =>
          (hNB S Q hSL hSame hϱ hM hj1 hj hZ hZ' hZtop c' (dataL hG _ B) hBC hrgN' hlC τ hτ hτN hH cb).2
      have h3 : τ ≤ (|CH| + 1) * (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁) := by
        rw [hτdef]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hCH1.le
      have h4 : Pn * (Cn * ((|CH| + 1) * (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁))) <
          2 * c₂₀ * min α₀ α₁ := by
        have e : Pn * (Cn * ((|CH| + 1) * (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁))) =
            (Pn / (Pn + 1)) * (Cn / (Cn + 1)) * (c₂₀ * min α₀ α₁) := by
          field_simp
        rw [e]
        have f1 : Pn / (Pn + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
        have f2 : Cn / (Cn + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
        have f3 : 0 ≤ Pn / (Pn + 1) := by positivity
        have f4 : 0 ≤ Cn / (Cn + 1) := by positivity
        have f5 : 0 < c₂₀ * min α₀ α₁ := by positivity
        have f6 : Pn / (Pn + 1) * (Cn / (Cn + 1)) ≤ 1 := by nlinarith only [f1, f2, f3, f4]
        nlinarith only [f6, f5]
      have h5 : Pn * (Cn * τ) ≤ Pn * (Cn * ((|CH| + 1) * (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hCn) hPn
      have h6 : Pn * ‖nestR c' Z (dataL hG _ B)‖ ≤ Pn * (Cn * τ) := mul_le_mul_of_nonneg_left h2 hPn
      linarith only [h1, h4, h5, h6]
    have hP : AnalyticAt ℂ (fun B' => projL hG (nestR c' Z (dataL hG _ B'))) B :=
      ((projL (ι := LBond (zoneT S Q Z j hj)) hG).analyticAt _).comp_of_eq hRan rfl
    exact ((hAnZ _ hRn).1).comp_of_eq hP rfl
  -- the left side is holomorphic on `𝒫` (`prop:near-derivatives`(iv)): `‖B‖_{∞,N_X} ⩽ σ(B)`, `X ⊂ Z ⊂ Z⁺`
  have hXZ : X ⊆ zPlus S Z j := fun x hx => by
    exact ⟨x, hXZ0 hx, by rw [dist_self]; have := Lattices.sp_pos (k := S.k) S.Lpos j; linarith⟩
  have hLHS : ∀ B ∈ D, AnalyticAt ℂ (nearTerm c' T.E X z) B := fun B hB => by
    obtain ⟨⟨⟨⟨hB1, hB2⟩, -⟩, -⟩, -⟩ := hB
    refine ((hiv' hMc).1 B ?_ ?_).1
    · have h1 := norm_restrictBonds_mono B (nearBonds_mono (zoneT S Q Z' j hj) hXZ (gridSide S (S.L ^ S.mM) n / 2))
      have h2 : ‖restrictBonds (nearBonds (zoneT S Q Z' j hj) (zPlus S Z j) (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤ σ B := by
        rw [hσdef]; unfold nearSigma
        have := Real.exp_pos (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j))
        have := norm_nonneg B
        nlinarith only [this, Real.exp_pos (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j))]
      have h3 : min cqR c₂₀ * min α₀ α₁ ≤ c₂₀ * min α₀ α₁ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hmn0.le
      have h4 : 0 < c₂₀ * min α₀ α₁ := mul_pos hc₂₀ hmn0
      have hB2' : σ B < min cqR c₂₀ * min α₀ α₁ := hB2
      linarith only [h1, h2, hB2', h3, h4]
    · rw [hCdQ]
      have hB1' : ‖B‖ < min r₁ (min (min rgA rgN) (P₀.C_d * (P₀.aV1' / P₀.C_d') / 2)) := hB1
      have := hB1'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      linarith only [this]
  -- the identity at the real points and on `𝒫`
  have key := real_points_lieC G hGc hG (D := D)
    (V := {B | (∀ cb, (B cb : Mat) ∈ G.lie) ∧ B ∈ D}) hDo hDc (fun B hB => hB.2) (fun B hB => hB.1)
    (fun B₁ hB₁ => by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hDo B₁ hB₁.2
      exact ⟨ε, hε, fun B hB hBn => ⟨hB, hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hBn)⟩⟩)
    ⟨0, fun cb => G.zero_mem_lie, by
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · show ‖(0 : LBond (zoneT S Q Z' j hj) → G.lieCSubmodule hG)‖ < _
        rw [norm_zero]; exact hrD
      all_goals
        show σ 0 < _
        rw [hσdef]
        unfold nearSigma
        simp only [norm_zero, mul_zero, add_zero]
        rw [show restrictBonds (nearBonds (zoneT S Q Z' j hj) (zPlus S Z j) (gridSide S (S.L ^ S.mM) n / 2))
          (0 : LBond (zoneT S Q Z' j hj) → G.lieCSubmodule hG) = 0 by
            funext cb; unfold restrictBonds; split_ifs <;> rfl, norm_zero]
        first | exact hs1 | exact hs2 | exact hs3 | exact mul_pos hcD hmn0⟩
    (F := fun B => nearTerm c' T.E X z B - nearTerm c T.E X z (projL hG (nestR c' Z (dataL hG _ B))))
    (fun B hB => ((hLHS B hB).sub (hRHS B hB)).differentiableAt.differentiableWithinAt)
    (fun B hB => by
      obtain ⟨hBl, ⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hB4⟩, hB5⟩⟩ := hB
      rw [sub_eq_zero]
      refine hNRl S Q hSL hSame hϱ hM hβd hnk hj1 hjn hjm hmn hZ hZ' hfarZ c c' hXl hfarX hα₀ hα₁
        (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T z hz rZ hrB hrc B hBl
        (hB1.trans_le (min_le_left _ _))
        (hB2.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hmn0.le)) ?_ ?_
      · have h1 : min cσ (min cA cN) / (|CH| + 1) ≤ cσ :=
          (div_le_self (le_min hcσ.le (le_min hcA.le hcN.le)) (by linarith [abs_nonneg CH])).trans
            (min_le_left _ _)
        exact hB3.le.trans h1
      · have h1 : Knb * σ B ≤ Knb * (1 / (Knb + 1) * rZ) := mul_le_mul_of_nonneg_left hB4.le hKnb
        have h2 : Knb * (1 / (Knb + 1) * rZ) < rZ := by
          rw [← mul_assoc, mul_one_div]
          have : Knb / (Knb + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
          nlinarith only [this, hrZ]
        exact lt_of_le_of_lt h1 h2)
  exact sub_eq_zero.1 (key B₀ hB₀D)

/-- **`lem:nested-boxes`(i)**: for `‖B‖_∞ < C_dε_*`, `‖B‖_∞ ⩽ r_g`, and `σ(B) < c_nb`, `𝓡` is holomorphic at `B`, has its
values in `𝔤` for `B` with values in `𝔤`, `𝓡(B)(c) = B(c)` at the bonds of the layer `j` of `𝐁_j(Z)`, and
`‖𝓡(B)‖_∞ ⩽ C_nbσ(B)`. The bound is that of `nestR_bound` at `τ = |C_𝓗|σ(B) + ε` (`tau_of_sigma`), for every small `ε > 0`. -/
theorem nested_i (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cnb Cnb rg : ℝ, 0 < cnb ∧ 0 ≤ Cnb ∧ 0 < rg ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z Z' : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z → IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z' →
      (∀ z ∈ Z, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 + 2 * sp S.L S.k j ≤ dist z w) →
    ∀ (c' : ZoneChart S Q Z' j (hjn.trans hnk)) (B : LBond (zoneT S Q Z' j (hjn.trans hnk)) → G.lieCSubmodule hG),
      ‖B‖ < Q.P.C_d * cubeEps S Q → ‖B‖ ≤ rg → nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B < cnb →
      (∀ cb, AnalyticAt ℂ (fun B' => nestR c' Z (dataL hG _ B') cb) B) ∧
      ((∀ cb, (B cb : Mat) ∈ G.lie) → ∀ cb, nestR c' Z (dataL hG _ B) cb ∈ G.lie) ∧
      ‖nestR c' Z (dataL hG _ B)‖ ≤ Cnb * nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B ∧
      ∀ (hZZ : Z ⊆ Z') (cb : LBond (zoneT S Q Z j (hjn.trans hnk))) (hsc : cb.scale = j),
        cb ∈ retainedLayerBonds (zoneT S Q Z j (hjn.trans hnk))
          ((zoneT S Q Z j (hjn.trans hnk)).ef '' ((zoneT S Q Z j (hjn.trans hnk)).ef ⁻¹' Z)) →
        nestR c' Z (dataL hG _ B) cb = dataL hG _ B (topBond Q hZZ (hjn.trans hnk) cb hsc) := by
  obtain ⟨cA, rgA, hcA, hrgA, hNA⟩ := nestR_analyticAt G hG hGc R₀ P₀ hP₀
  obtain ⟨cN, Cn, rgN, hcN, hCn, hrgN, hNB⟩ := nestR_bound G hG hGc R₀ P₀ hP₀
  obtain ⟨cRe, rgR, hcRe, hrgR, hNR⟩ := nestR_real G hG hGc R₀ P₀ hP₀
  set CH := nearCH0 R₀.L P₀ with hCHdef
  have hCH1 : 0 < |CH| + 1 := by positivity
  set c₀ := min cA (min cN cRe) with hc₀def
  have hc₀ : 0 < c₀ := lt_min hcA (lt_min hcN hcRe)
  refine ⟨c₀ / (2 * (|CH| + 1)), Cn * |CH|, min (min rgA rgN) (min rgR (1 / 2)), by positivity,
    mul_nonneg hCn (abs_nonneg _), lt_min (lt_min hrgA hrgN) (lt_min hrgR (by norm_num)), ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn Z Z' hZ hZ' hfarZ c' B hBC hBr hσ
  have hj : j ≤ S.k := hjn.trans hnk
  have hBd : ‖dataL hG _ B‖ = ‖B‖ := norm_dataL hG _ B
  have hBC' : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [hBd]; exact hBC
  have hlC : ∀ cb, dataL hG _ B cb ∈ G.lieC := fun cb => (B cb).2
  have hfarZ' : ∀ z ∈ Z, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w := fun z hz' w hw => by
    have := hfarZ z hz' w hw; have := Lattices.sp_pos (k := S.k) S.Lpos j; linarith
  have hZtop := top_of_deep S Q hM hnk hj1 hjn hfarZ'
  set σ := nearSigma Q Z' hj Z n P₀.δ B with hσdef
  have hσ0 : 0 ≤ σ := by rw [hσdef]; unfold nearSigma; positivity
  have hσh : |CH| * σ ≤ c₀ / 2 := by
    have := mul_le_mul_of_nonneg_left hσ.le hCH1.le
    have e : (|CH| + 1) * (c₀ / (2 * (|CH| + 1))) = c₀ / 2 := by field_simp
    nlinarith only [this, e, hσ0]
  -- `τ = |C_𝓗|σ(B) + ε`, for `0 < ε ⩽ c₀/2`
  have hτ : ∀ ε, 0 < ε → ε ≤ c₀ / 2 → 0 < |CH| * σ + ε ∧ |CH| * σ + ε ≤ c₀ ∧
      ∀ μ y, (∃ z ∈ Z, dist (S.ef y) z ≤ sp S.L S.k j) →
        sp S.L S.k j * ‖zoneH c' (dataL hG _ B) μ y‖ ≤ |CH| * σ + ε := fun ε hε hεc => by
    refine ⟨by positivity, by linarith only [hσh, hεc], fun μ y hy => ?_⟩
    have h1 := tau_of_sigma G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ' hfarZ c' B hBC μ y hy
    have h2 : CH * σ ≤ |CH| * σ := mul_le_mul_of_nonneg_right (le_abs_self CH) hσ0
    linarith only [h1, h2, hε]
  obtain ⟨hτ0, hτc, hH⟩ := hτ (c₀ / 2) (by positivity) le_rfl
  have hrgA' : ‖dataL hG _ B‖ ≤ rgA := by rw [hBd]; exact hBr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrgN' : ‖dataL hG _ B‖ ≤ rgN := by rw [hBd]; exact hBr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrgR' : ‖dataL hG _ B‖ ≤ rgR := by rw [hBd]; exact hBr.trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨fun cb => ?_, fun hBl cb => ?_, ?_, fun hZZ cb hsc hcb => ?_⟩
  · exact (hNA S Q hSL hSame hϱ hM hj1 hj hZ hZ' hZtop c' (dataL hG _ B) hBC' hrgA' hlC _ hτ0
      (hτc.trans (min_le_left _ _)) hH cb).comp_of_eq ((dataL hG _).analyticAt B) rfl
  · exact hNR S Q hSL hSame hϱ hM hj1 hj hZ hZ' hZtop c' (dataL hG _ B) hBC' hrgR' hBl _ hτ0
      (hτc.trans ((min_le_right _ _).trans (min_le_right _ _))) hH cb
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun cb => ?_
    refine le_of_forall_pos_le_add fun η hη => ?_
    set ε := min (c₀ / 2) (η / (Cn + 1)) with hεdef
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    obtain ⟨hτ0', hτc', hH'⟩ := hτ ε hε (min_le_left _ _)
    have h1 := (hNB S Q hSL hSame hϱ hM hj1 hj hZ hZ' hZtop c' (dataL hG _ B) hBC' hrgN' hlC _ hτ0'
      (hτc'.trans ((min_le_right _ _).trans (min_le_left _ _))) hH' cb).2
    have h2 : Cn * ε ≤ η := by
      have h3 : ε ≤ η / (Cn + 1) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h3
      nlinarith only [h3, hCn, hε]
    have e : Cn * (|CH| * σ + ε) = Cn * |CH| * σ + Cn * ε := by ring
    linarith only [h1, h2, e]
  · refine nestR_top Q hZZ hj c' (dataL hG _ B) hBC' hlC cb hsc hcb ?_
    have h1 := norm_le_pi_norm (dataL hG _ B) (topBond Q hZZ hj cb hsc)
    have h2 : ‖dataL hG _ B‖ ≤ 1 / 2 := by
      rw [hBd]; exact hBr.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h3 := Real.log_two_gt_d9
    linarith only [h1, h2, h3]

end RetainedSmallField
end CoreLean

end
