module

public import CoreLean.RetainedBackgroundCurrentRemainder
public import CoreLean.RetainedBackgroundCurrentDerivative
public import CoreLean.RetainedBackgroundDivergence

@[expose] public section

/-! Weighted current remainder and curvature estimates on the whole torus. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceOperators SequenceIndex
  RetainedGauge WalkLocal PairConcrete SFBounds SmallFieldBlocks LatticeKappa LatticePaths Transports BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- Each corner of a current plaquette is within two fine steps. -/
private theorem background_current_stencil_steps (x : Fine) (i j : Fin 4) (y : Fine)
    (hy : y ∈ ({x, x - unit _ i} : Finset Fine)) :
    PlaqIn {z : Fine | Blocks.d1 x z ≤ 2} i j y := by
  have next {z : Fine} (hz : Blocks.d1 x z ≤ 1) (k : Fin 4) : Blocks.d1 x (z + unit _ k) ≤ 2 :=
    (d1_triangle _ z _).trans (Nat.add_le_add hz (d1_add_unit_le z k))
  have hself : Blocks.d1 x x ≤ 2 := by simp only [d1_self]; norm_num
  rcases Finset.mem_insert.mp hy with hEq | hb
  · rw [hEq]
    exact ⟨hself, (d1_add_unit_le x i).trans (by norm_num), (d1_add_unit_le x j).trans (by norm_num),
      next (d1_add_unit_le x i) j⟩
  · rw [Finset.mem_singleton.mp hb, PlaqIn, sub_add_cancel]
    exact ⟨(d1_sub_unit_le x i).trans (by norm_num), hself, next (d1_sub_unit_le x i) j,
      (d1_add_unit_le x j).trans (by norm_num)⟩

private theorem background_stencil_spacing (x : Fine) :
    let s := sp S.L S.k (S.toDomSeq.sc x - 1)
    a0 S ≤ s ∧ s ≤ vectorBlockSpacing S x ∧ vectorBlockSpacing S x ≤ (S.L : ℝ) * s := by
  intro s
  have h₀ : sp S.L S.k 0 = a0 S := by simp [sp, a0]
  have h₁ : sp S.L S.k (S.toDomSeq.sc x) = vectorBlockSpacing S x := by
    unfold sp vectorBlockSpacing a0
    ring
  refine ⟨h₀ ▸ S.sp_mono (Nat.zero_le _), h₁ ▸ S.sp_mono (Nat.sub_le _ _), ?_⟩
  rw [← h₁]
  change sp S.L S.k _ ≤ (S.L : ℝ) * sp S.L S.k _
  rw [← SeqDom.sp_succ]
  exact S.sp_mono (by omega)

private theorem background_stencil_input (U : Cfg) (A : Forms) (w : Bp S → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hw : landauWeightOfRate δ w)
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (x z : Fine) (hNear : Blocks.d1 x z ≤ 2) :
    let s := sp S.L S.k (S.toDomSeq.sc x - 1)
    let d := (S.L : ℝ)^2 * Real.exp (6 * δ) * landauFieldNorm U w A / landauSiteWeight w x
    (∀ i, s * ‖A i z‖ ≤ d) ∧ (∀ i j, s^2 * ‖Dfw (aC S) U i (A j) z‖ ≤ d) := by
  intro s d
  let C := (S.L : ℝ)^2 * Real.exp (6 * δ)
  let v := vectorBlockSpacing S z
  have hwx : 0 < landauSiteWeight w x := hw.1 _
  have hwz : 0 < landauSiteWeight w z := hw.1 _
  obtain ⟨hW, hS⟩ := landau_near_weight_spacing hδ hRM w hw x z hNear
  have hS' : s ≤ (S.L : ℝ) * v := (background_stencil_spacing x).2.1.trans hS
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hS'' : s ≤ (S.L : ℝ)^2 * v := hS'.trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [hL, sq_nonneg ((S.L : ℝ) - 1)]) (vectorBlockSpacing_pos S z).le)
  constructor
  · intro i
    apply (le_div_iff₀ hwx).2
    rw [mul_comm _ (landauSiteWeight w x), ← mul_assoc]
    have h := (landauValue_sample_le w (-1) A i z).trans (show _ ≤ landauFieldNorm U w A from le_max_left _ _)
    rw [neg_neg, Real.rpow_one] at h
    calc
      _ ≤ ((Real.exp (6 * δ) * landauSiteWeight w z) * ((S.L : ℝ)^2 * v)) * ‖A i z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hW hS'' (Lattices.sp_pos S.Lpos _).le
          (mul_nonneg (Real.exp_pos _).le hwz.le)) (norm_nonneg _)
      _ = C * (landauSiteWeight w z * v * ‖A i z‖) := by unfold C; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by unfold C; positivity)
  · intro i j
    apply (le_div_iff₀ hwx).2
    rw [mul_comm _ (landauSiteWeight w x), ← mul_assoc]
    have h := (landauValue_sample_le w (-2) (fun ij : Fin 4 × Fin 4 =>
      Dfw (aC S) U ij.1 (A ij.2)) (i,j) z).trans
        (show _ ≤ landauFieldNorm U w A from le_max_right _ _)
    rw [neg_neg, Real.rpow_ofNat] at h
    calc
      _ ≤ ((Real.exp (6 * δ) * landauSiteWeight w z) * ((S.L : ℝ) * v)^2) *
          ‖Dfw (aC S) U i (A j) z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hW
          (pow_le_pow_left₀ (Lattices.sp_pos S.Lpos _).le hS' 2) (sq_nonneg _)
          (mul_nonneg (Real.exp_pos _).le hwz.le)) (norm_nonneg _)
      _ = C * (landauSiteWeight w z * v^2 * ‖Dfw (aC S) U i (A j) z‖) := by unfold C; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by unfold C; positivity)

omit [NeZero N] in
private theorem background_stencil_mem_previous
    (hRM : 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (x z : Fine) (hz : Blocks.d1 x z ≤ 2) :
    S.ef z ∈ S.Ω (S.toDomSeq.sc x-1) := by
  let n := S.toDomSeq.sc x - 1
  have hL : (4 : ℝ) ≤ 8 * S.L := by have := S.Lpos; exact_mod_cast (show 4 ≤ 8 * S.L from by omega)
  have hRM₀ : (4 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
  ((mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg S.L)).trans_eq (by ring)).trans hRM
  have hRM' : 4 * S.L ≤ S.R * S.L ^ S.mM := by exact_mod_cast hRM₀
  have hd : dist (S.ef z) (S.ef x) ≤ 2 * a0 S := by
    rw [dist_eq_norm, norm_emb_sub S.Lpos (N0_eq S)]
    have hz' : Blocks.d1 z x ≤ 2 := by rw [d1_comm]; exact hz
    have h := (Blocks.dinf_le_d1 z x).trans hz'
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (a0_pos S).le
  have h := (background_stencil_spacing x).1
  have hx := (background_stencil_spacing x).2.1
  apply S.layer_bonds_i_four hRM' (S.toDomSeq.sc_le x) (S.ef_mem_sc x)
  exact hd.trans (by
    have he : sp S.L S.k (S.toDomSeq.sc x) = vectorBlockSpacing S x := by
      unfold sp vectorBlockSpacing a0; ring
    rw [he]
    linarith only [h, hx, (a0_pos S).le])

private theorem background_stencil_plaquette (hG : G.LieInput) (U : Cfg) (α : ℝ)
    (hU : RegularField S hG U α)
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (x : Fine) :
    let s := sp S.L S.k (S.toDomSeq.sc x - 1)
    let Z := {z : Fine | Blocks.d1 x z ≤ 2}
    ∀ i j y, i ≠ j → PlaqIn Z i j y → hs ((plaq U i j y : Mat) - 1) ≤ α * (a0 S / s)^2 := by
  intro s Z i j y hij hy
  let n := S.toDomSeq.sc x-1
  have hNear (z : Fine) (hz : z ∈ Z) : S.ef z ∈ S.Ω n :=
    background_stencil_mem_previous hRM x z hz
  exact (hU.2 n ((Nat.sub_le _ _).trans (S.toDomSeq.sc_le x))).1 i j y hij
    ⟨hNear y hy.1,hNear _ hy.2.1,hNear _ hy.2.2.1,hNear _ hy.2.2.2⟩

/-- The plaquette estimate at an interior stencil only reads that
stencil and its preceding-scale component of the support. -/
theorem retained_background_stencil_plaquette_of_region
    (U : Cfg) (W : Set Fine) {α : ℝ}
    (hRM : 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j) (α*(a0 S/sp S.L S.k j)^2))
    (x : Fine) (hW : ∀ z : Fine, Blocks.d1 x z ≤ 2 → z ∈ W) :
    let s := sp S.L S.k (S.toDomSeq.sc x-1)
    ∀ i j y, i ≠ j → PlaqIn {z : Fine | Blocks.d1 x z ≤ 2} i j y →
      hs ((plaq U i j y : Mat)-1) ≤ α*(a0 S/s)^2 := by
  intro s i j y _ hy
  let n := S.toDomSeq.sc x-1
  have hNear (z : Fine) (hz : Blocks.d1 x z ≤ 2) : z ∈ W ∩ S.toDomSeq.Ω n :=
    ⟨hW z hz,S.mem_toDomSeq_Ω.mpr (background_stencil_mem_previous hRM x z hz)⟩
  exact hP n ((Nat.sub_le _ _).trans (S.toDomSeq.sc_le x)) i j y
    ⟨hNear y hy.1,hNear _ hy.2.1,hNear _ hy.2.2.1,hNear _ hy.2.2.2⟩
private theorem background_weighted_stencil_transfer (w : Bp S → ℝ) (x : Fine) (u Q P E : ℝ)
    (hw : 0 < landauSiteWeight w x) (hu : 0 ≤ u)
    (hF : sp S.L S.k (S.toDomSeq.sc x-1)^3*u ≤ Q*((S.L : ℝ)^2*E*P/landauSiteWeight w x)) :
    landauSiteWeight w x*vectorBlockSpacing S x^3*u ≤ Q*((S.L : ℝ)^5*E*P) := by
  let s := sp S.L S.k (S.toDomSeq.sc x-1)
  have hS := (background_stencil_spacing x).2.2
  calc
    _ ≤ landauSiteWeight w x*(((S.L : ℝ)*s)^3)*u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (vectorBlockSpacing_pos S x).le hS 3) hw.le) hu
    _ = (landauSiteWeight w x*(S.L : ℝ)^3)*(s^3*u) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hF (by positivity)).trans_eq (by field_simp [hw.ne'])

/-- Uniform weighted bound for the exact curvature term and the
derivative of the nonlinear current remainder. -/
theorem retained_background_weighted_remainder_at (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (U : Cfg) (A K : Forms)
    (hA : ∀ i x, A i x ∈ G.lieC) (hK : ∀ i x, K i x ∈ G.lieC)
    {α ρ δ : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    (hαs : α ≤ 1 / (48 * Real.sqrt N)) (hρs : 2 * ρ ≤ 1 / (48 * Real.sqrt N))
    (hU : LatticeKappa.IsGField G U)
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSmall : (S.L : ℝ)^2 * landauFieldNorm U (fun _ => 1) A ≤ ρ)
    (w : Bp S → ℝ) (hw : landauWeightOfRate δ w)
    (i : Fin 4) (x : Fine)
    (hPlaq : ∀ j k y, j ≠ k → PlaqIn {z : Fine | Blocks.d1 x z ≤ 2} j k y →
      hs ((plaq U j k y : Mat)-1) ≤ α*(a0 S/sp S.L S.k (S.toDomSeq.sc x-1))^2) :
    let M := (S.L : ℝ)^5 * Real.exp (6 * δ) * landauFieldNorm U w K
    landauSiteWeight w x * vectorBlockSpacing S x^3 * ‖fderiv ℂ (retainedBackgroundCurrentRemainder hG U i x) A K‖ ≤
      (512 * N * (3 * (2 * ρ) * (2 * ρ) + 3 * (2 * ρ) * α + (2 * ρ)^3) / ρ) * M ∧
    landauSiteWeight w x * vectorBlockSpacing S x^3 * ‖Kop (aC S) U K i x‖ ≤ (60 * Real.sqrt N * α) * M := by
  intro M
  let E := Real.exp (6 * δ)
  let C := 512 * (N : ℝ) * (3 * (2 * ρ) * (2 * ρ) + 3 * (2 * ρ) * α + (2 * ρ)^3) / ρ
  let P := landauFieldNorm U w K
  have hP : 0 ≤ P := landauFieldNorm_nonneg U w (fun y => (hw.1 y).le) K
  by_cases hP₀ : P = 0
  · have hZero : K = 0 := by
      funext i x
      have h := (landauValue_sample_le w (-1) K i x).trans (show _ ≤ P from le_max_left _ _)
      rw [hP₀, neg_neg, Real.rpow_one] at h
      have hwx : 0 < landauSiteWeight w x := hw.1 _
      have hNorm := (nonpos_of_mul_nonpos_right h (mul_pos hwx (vectorBlockSpacing_pos S x)))
      exact norm_eq_zero.mp (le_antisymm hNorm (norm_nonneg _))
    have hM : M = 0 := by change _ * P = 0; rw [hP₀, mul_zero]
    rw [hM, mul_zero, mul_zero, hZero]
    constructor
    · simp
    · simp [Kop, Ds2, D1, Ds1, Dfw, Dbw, Lap, Ad]
  have hPpos : 0 < P := lt_of_le_of_ne hP (Ne.symm hP₀)
  have hOne : landauWeightOfRate (S := S) 0 (fun _ => 1) := by simp [landauWeightOfRate]
  have sample :
      let s := sp S.L S.k (S.toDomSeq.sc x - 1)
      let d := (S.L : ℝ)^2 * E * P / landauSiteWeight w x
      s^3 * ‖fderiv ℂ (retainedBackgroundCurrentRemainder hG U i x) A K‖ ≤ C * d ∧
      s^3 * ‖Kop (aC S) U K i x‖ ≤ (60 * Real.sqrt N * α) * d := by
    intro s d
    let Z := {z : Fine | Blocks.d1 x z ≤ 2}
    have hxw : 0 < landauSiteWeight w x := hw.1 _
    have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    have hd : 0 < d := div_pos (mul_pos (mul_pos (sq_pos_of_pos hL) (Real.exp_pos _)) hPpos) hxw
    have hs := (background_stencil_spacing x).1
    have hspos := (a0_pos S).trans_le hs
    have hLocal := fun j y hy => background_current_stencil_steps x j i y hy
    have hA' (z : Fine) (hz : z ∈ Z) :=
      background_stencil_input U A (fun _ => 1) le_rfl hOne hRM x z hz
    have hK' (z : Fine) (hz : z ∈ Z) :=
      background_stencil_input U K w hδ hw hRM x z hz
    refine ⟨retained_background_current_remainder_derivative hG hGc hconn U hU A K hA hK
      Z i x hs hα hρ hd hαs hρs hLocal hPlaq
      (fun j z hz => ((hA' z hz).1 j).trans (by simpa [landauSiteWeight] using hSmall))
      (fun j k z hz => ((hA' z hz).2 j k).trans (by simpa [landauSiteWeight] using hSmall))
      (fun j z hz => (hK' z hz).1 j) (fun j k z hz => (hK' z hz).2 j k), ?_⟩
    have h := (gauge_curvature_terms_on_stencil hG U K Z x i hs hα hαs hU hLocal hPlaq
      (fun j z hz => (le_div_iff₀ hspos).2 (by rw [mul_comm]; exact (hK' z hz).1 j))).2
    rw [mul_comm (s^3)]
    exact (le_div_iff₀ (pow_pos hspos 3)).1 h
  exact ⟨background_weighted_stencil_transfer w x _ C P E (hw.1 _) (norm_nonneg _) sample.1,
    background_weighted_stencil_transfer w x _ _ P E (hw.1 _) (norm_nonneg _) sample.2⟩

theorem retained_background_weighted_remainder (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (U : Cfg) (A K : Forms)
    (hA : ∀ i x, A i x ∈ G.lieC) (hK : ∀ i x, K i x ∈ G.lieC)
    {α ρ δ : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    (hαs : α ≤ 1 / (48 * Real.sqrt N)) (hρs : 2 * ρ ≤ 1 / (48 * Real.sqrt N))
    (hU : RegularField S hG U α)
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSmall : (S.L : ℝ)^2 * landauFieldNorm U (fun _ => 1) A ≤ ρ)
    (w : Bp S → ℝ) (hw : landauWeightOfRate δ w) :
    let M := (S.L : ℝ)^5 * Real.exp (6 * δ) * landauFieldNorm U w K
    landauValueNorm w (-3) (fun i x => fderiv ℂ (retainedBackgroundCurrentRemainder hG U i x) A K) ≤
      (512 * N * (3 * (2 * ρ) * (2 * ρ) + 3 * (2 * ρ) * α + (2 * ρ)^3) / ρ) * M ∧
    landauValueNorm w (-3) (Kop (aC S) U K) ≤ (60 * Real.sqrt N * α) * M := by
  intro M
  have hAt (i : Fin 4) (x : Fine) :=
    retained_background_weighted_remainder_at hG hGc hconn U A K hA hK hα hρ hδ hαs hρs hU.1
      hRM hSmall w hw i x (background_stencil_plaquette hG U α hU hRM x)
  constructor
  · apply landauValueNorm_le
    intro i x
    simpa only [neg_neg,Real.rpow_ofNat] using (hAt i x).1
  · apply landauValueNorm_le
    intro i x
    simpa only [neg_neg,Real.rpow_ofNat] using (hAt i x).2
/-- The nonlinear current remainder is bounded by the first-order
size of the move, with its physical third-order spacing. -/
theorem retained_background_remainder_value_at (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (U : Cfg) (A : Forms)
    (hA : ∀ i x, A i x ∈ G.lieC) {α ρ : ℝ} (hα : 0 ≤ α)
    (hαs : α ≤ 1 / (48 * Real.sqrt N)) (hρs : ρ ≤ 1 / (48 * Real.sqrt N))
    (hU : LatticeKappa.IsGField G U)
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSmall : (S.L : ℝ)^2 * landauFieldNorm U (fun _ => 1) A ≤ ρ)
    (i : Fin 4) (x : Fine)
    (hPlaq : ∀ j k y, j ≠ k → PlaqIn {z : Fine | Blocks.d1 x z ≤ 2} j k y →
      hs ((plaq U j k y : Mat)-1) ≤ α*(a0 S/sp S.L S.k (S.toDomSeq.sc x-1))^2) :
    landauSiteWeight (fun _ => 1) x*vectorBlockSpacing S x^(-(-3 : ℝ))*‖retainedBackgroundCurrentRemainder hG U i x A‖ ≤
      (512 * (N : ℝ) * (3 * ρ + 3 * α + ρ^2) * (S.L : ℝ)^5) *
        landauFieldNorm U (fun _ => 1) A := by
  let P := landauFieldNorm U (fun _ => 1) A
  let d := (S.L : ℝ)^2 * P
  let C := 512 * (N : ℝ) * (3 * ρ + 3 * α + ρ^2)
  have hP : 0 ≤ P := landauFieldNorm_nonneg U _ (fun _ => zero_le_one) _
  have hd : 0 ≤ d := mul_nonneg (sq_nonneg _) hP
  have hOne : landauWeightOfRate (S := S) 0 (fun _ => 1) := by simp [landauWeightOfRate]
  let s := sp S.L S.k (S.toDomSeq.sc x - 1)
  let Z := {z : Fine | Blocks.d1 x z ≤ 2}
  let F := retainedBackgroundCurrentRemainder hG U i x A
  have hs : a0 S ≤ s := (background_stencil_spacing x).1
  have hspos := (a0_pos S).trans_le hs
  have hLocal := fun j y hy => background_current_stencil_steps x j i y hy
  have hIn (z : Fine) (hz : z ∈ Z) :=
    background_stencil_input U A (fun _ => 1) le_rfl hOne hRM x z hz
  have hVal (j : Fin 4) (z : Fine) (hz : z ∈ Z) : ‖A j z‖ ≤ d / s :=
    (le_div_iff₀ hspos).2 (by rw [mul_comm]; simpa [d,P,landauSiteWeight] using (hIn z hz).1 j)
  have hGrad (j k : Fin 4) (z : Fine) (hz : z ∈ Z) :
      ‖Dfw (aC S) U j (A k) z‖ ≤ d / s^2 :=
    (le_div_iff₀ (sq_pos_of_pos hspos)).2 (by rw [mul_comm]; simpa [d,P,landauSiteWeight] using (hIn z hz).2 j k)
  have hM : ‖F‖ ≤ 512 * (N : ℝ) * ((3 * d * d + 3 * d * α + d^3) / s^3) :=
    current_remainder_on_stencil hG hGc hconn U A Z x i hA hs hα hd hd hαs
      (hSmall.trans hρs) hU hLocal hPlaq hVal hGrad
  have hS := (background_stencil_spacing x).2.2
  have hLocal' : s^3 * ‖F‖ ≤ C * d := by
    rw [mul_comm]
    apply (le_div_iff₀ (pow_pos hspos 3)).1
    refine hM.trans ?_
    have hQ : 3 * d * d + 3 * d * α + d^3 ≤ (3 * ρ + 3 * α + ρ^2) * d := by
      calc
        _ = (3 * d + 3 * α + d^2) * d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hSmall (by norm_num)) le_rfl)
            (pow_le_pow_left₀ hd hSmall 2)) hd
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hQ (pow_pos hspos 3).le)
      (by positivity : 0 ≤ 512 * (N : ℝ))).trans_eq ?_
    unfold C
    ring
  simp only [landauSiteWeight, one_mul, neg_neg, Real.rpow_ofNat]
  calc
    _ ≤ ((S.L : ℝ) * s)^3 * ‖F‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le hS 3) (norm_nonneg _)
    _ = (S.L : ℝ)^3 * (s^3 * ‖F‖) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hLocal' (by positivity)).trans_eq (by unfold C d P; ring)

theorem retained_background_remainder_value (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (U : Cfg) (A : Forms)
    (hA : ∀ i x, A i x ∈ G.lieC) {α ρ : ℝ} (hα : 0 ≤ α)
    (hαs : α ≤ 1 / (48 * Real.sqrt N)) (hρs : ρ ≤ 1 / (48 * Real.sqrt N))
    (hU : RegularField S hG U α)
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSmall : (S.L : ℝ)^2 * landauFieldNorm U (fun _ => 1) A ≤ ρ) :
    landauValueNorm (fun _ => 1) (-3) (fun i x => retainedBackgroundCurrentRemainder hG U i x A) ≤
      (512 * (N : ℝ) * (3 * ρ + 3 * α + ρ^2) * (S.L : ℝ)^5) *
        landauFieldNorm U (fun _ => 1) A := by
  apply landauValueNorm_le
  intro i x
  exact retained_background_remainder_value_at hG hGc hconn U A hA hα hαs hρs hU.1 hRM hSmall
    i x (background_stencil_plaquette hG U α hU hRM x)
end

end CoreLean.RetainedVariational
