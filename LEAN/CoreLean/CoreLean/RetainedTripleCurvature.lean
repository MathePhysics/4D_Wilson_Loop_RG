module

public import CoreLean.RetainedDivergenceFixedHessian
public import CoreLean.RetainedCubicGradient
public import CoreLean.RetainedLinearisingPairNorms
public import CoreLean.CauchyBanach

@[expose] public section

/-! Weighted fine estimates on the actual curvature stencils. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete Blocks
  BlockFormDirichlet LatticePaths SmallFieldBlocks SFBounds Metric Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "spc[" x "]" => vectorBlockSpacing S x
local notation "E[" σ "]" => Real.exp (σ * (4 + 3 * (S.L : ℝ)))
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

private theorem triple_star_distance (hRM : 1 ≤ S.R * S.L ^ S.mM)
    (x y z : Fine) (u v : Fin 4) (hy : y = x ∨ ∃ κ : Fin 4, y = x - unit _ κ)
    (hz : z ∈ ({y,y + unit _ u,y + unit _ v,y + unit _ u + unit _ v} : Finset Fine)) :
    S.dF x z ≤ 3 * (S.L : ℝ) := by
  have hxy : S.dF x y ≤ S.L := by
    rcases hy with rfl | ⟨κ, rfl⟩
    · rw [S.dF_self]
      exact Nat.cast_nonneg _
    · exact (dF_unit_le S hRM x κ).2
  have hyz : S.dF y z ≤ 2 * (S.L : ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [S.dF_self]
      positivity
    · exact (dF_unit_le S hRM y u).1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))
    · exact (dF_unit_le S hRM y v).1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))
    · exact (S.dF_triangle _ (y + unit _ u) _).trans
        ((add_le_add (dF_unit_le S hRM y u).1 (dF_unit_le S hRM (y + unit _ u) v).1).trans_eq (by ring))
  exact (S.dF_triangle x y z).trans ((add_le_add hxy hyz).trans_eq (by ring))

theorem triple_star_weight (hRM : 1 ≤ S.R * S.L ^ S.mM)
    (w : Bp S → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (hw : landauWeightOfRate σ w)
    (x y z : Fine) (u v : Fin 4) (hy : y = x ∨ ∃ κ : Fin 4, y = x - unit _ κ)
    (hz : z ∈ ({y,y + unit _ u,y + unit _ v,y + unit _ u + unit _ v} : Finset Fine)) :
    landauSiteWeight w x ≤ E[σ] * landauSiteWeight w z := by
  let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let q : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  have hp : S.dF p.val x ≤ 2 := by rw [S.dF_comm]; exact dF_bc_le S x
  have hq : S.dF z q.val ≤ 2 := dF_bc_le S z
  have hd : dB S p q ≤ 4 + 3 * (S.L : ℝ) := by
    change S.dF p.val q.val ≤ _
    have h₁ := S.dF_triangle p.val x q.val
    have h₂ := S.dF_triangle x z q.val
    linarith only [h₁,h₂,hp,hq,triple_star_distance hRM x y z u v hy hz]
  exact (hw.2 p q).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd hσ)) (hw.1 q).le)

theorem triple_scaled_sample (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    {x z : Fine} {E M p : ℝ} (hE : 0 ≤ E) (hp : 0 ≤ p) (m : ℕ)
    (hWeight : landauSiteWeight w x ≤ E * landauSiteWeight w z)
    (hScale : S.toDomSeq.sc x ≤ S.toDomSeq.sc z + 1)
    (hSample : landauSiteWeight w z * spc[z]^m * p ≤ M) :
    p ≤ (S.L : ℝ)^m / spc[x]^m * (E * M / landauSiteWeight w x) := by
  have hx : 0 < landauSiteWeight w x := hw _
  have hz : 0 < landauSiteWeight w z := hw _
  have ha : 0 < spc[x] := vectorBlockSpacing_pos S x
  have hc : 0 < spc[z] := vectorBlockSpacing_pos S z
  have hSp : spc[x] ≤ (S.L : ℝ) * spc[z] := by
    have h := S.sp_mono hScale
    rw [SeqDom.sp_succ] at h
    simpa only [vectorBlockSpacing, sp, mul_comm] using h
  have hsPow := (pow_le_pow_left₀ ha.le hSp m).trans_eq (mul_pow (S.L : ℝ) (spc[z]) m)
  have hBound : p * (landauSiteWeight w x * spc[x]^m) ≤ ((S.L : ℝ)^m * E) * M := by
    calc
      _ ≤ p * ((E * landauSiteWeight w z) * ((S.L : ℝ)^m * spc[z]^m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hWeight hsPow (pow_nonneg ha.le m) (mul_nonneg hE hz.le)) hp
      _ = ((S.L : ℝ)^m * E) * (landauSiteWeight w z * spc[z]^m * p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSample (mul_nonneg (by positivity) hE)
  exact ((le_div_iff₀ (mul_pos hx (pow_pos ha m))).2 hBound).trans_eq (by field_simp [ha.ne', hx.ne'])

/-- The compressed curvature correction, with its output and input
measured using the same determining-block weight. -/
theorem retained_triple_weighted_hessian_value (hG : G.LieInput) (D : Set Fine) (U : Cfg)
    (hRM : 1 ≤ S.R * S.L ^ S.mM) {ε σ : ℝ} (hε : 0 ≤ ε) (hεh : ε ≤ 1 / 2) (hσ : 0 ≤ σ)
    (hP : ∀ j ≤ S.k, PlaqBound U (S.toDomSeq.Ω j ∩ nearD S D)
      (ε * (a0 S / sp S.L S.k j)^2))
    (hTr : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) (A : Forms)
    (w : Bp S → ℝ) (hw : landauWeightOfRate σ w) :
    landauValueNorm w (-3) (piF1 hG D (hessOp' (aC S) hG U A)) ≤
      (252 * (N : ℝ) * Real.sqrt N * Real.sqrt N * (S.L : ℝ)^3 * ε) * E[σ] * landauFieldNorm U w A := by
  have hRM' : 1 ≤ S.toDomSeq.RM := by rw [toDomSeq_RM]; exact_mod_cast hRM
  let C := 252 * (N : ℝ) * Real.sqrt N * Real.sqrt N * (S.L : ℝ)^3 * ε
  let n := landauFieldNorm U w A
  have hn : 0 ≤ n := landauFieldNorm_nonneg U _ (fun y => (hw.1 y).le) A
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  apply landauValueNorm_le
  intro i x
  rw [neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  let wx := landauSiteWeight w x
  have hxPos : 0 < wx := hw.1 _
  by_cases hx : x ∈ bondsOf D i
  · let m := E[σ] * n / wx
    have hm : 0 ≤ m := div_nonneg (mul_nonneg (Real.exp_pos _).le hn) hxPos.le
    have h := retainedDivergence_regional_hessian_at_of_local hG D U hRM' hε hεh hP hTr A i x hx hm
      (by
        intro u v y hc z hz l
        have hy : y = x ∨ ∃ κ : Fin 4, y = x - unit _ κ := by
          rcases hc with ⟨_, e | e⟩ | ⟨_, e | e⟩
          · exact Or.inl e
          · exact Or.inr ⟨v, eq_sub_of_add_eq e⟩
          · exact Or.inr ⟨u, eq_sub_of_add_eq e⟩
          · exact Or.inl e
        have hW := triple_star_weight hRM w hσ hw x y z u v hy hz
        have hScale := (retainedHessian_stencil hRM' hx hc hz).2
        have hNorm : landauValueNorm w (-1) A ≤ n := le_max_left _ _
        have hSample := (landauValue_sample_le w (-1) A l z).trans hNorm
        have hBound : landauSiteWeight w z * spc[z] ^ (1 : ℕ) * ‖A l z‖ ≤ n := by
          simpa only [neg_neg, Real.rpow_one, pow_one] using hSample
        simpa only [pow_one] using triple_scaled_sample w hw.1 (Real.exp_pos _).le (norm_nonneg _) 1 hW hScale hBound)
    change wx * spc[x]^3 * ‖piF1 hG D (hessOp' (aC S) hG U A) i x‖ ≤ C * E[σ] * n
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h hxPos.le).trans_eq ?_
    dsimp only [m]
    field_simp [hxPos.ne']
    ring
  · have he : piF1 hG D (hessOp' (aC S) hG U A) i x = 0 := by simp [piF1,hx]
    rw [he,norm_zero,mul_zero]
    exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) hn

private theorem triple_cubic_star_contains {v μ : Fin 4} {x y : Fine}
    (hy : y ∈ ({x, x - unit _ v} : Finset Fine)) : Contains v μ y μ x := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact Or.inr ⟨rfl, Or.inr hy⟩
  · exact Or.inr ⟨rfl, Or.inl (sub_add_cancel _ _)⟩

private theorem triple_cubic_star_sample (hRM : 1 ≤ S.R * S.L ^ S.mM)
    (hRM' : 1 ≤ S.toDomSeq.RM) (D : Set Fine) (x : Fine) (μ : Fin 4) (hx : x ∈ bondsOf D μ)
    (w : Bp S → ℝ) {σ M : ℝ} (hσ : 0 ≤ σ) (hw : landauWeightOfRate σ w)
    (v : Fin 4) (y : Fine) (hy : y ∈ ({x,x - unit _ v} : Finset Fine)) (z : Fine)
    (hz : z ∈ ({y,y + unit _ v,y + unit _ μ,y + unit _ v + unit _ μ} : Finset Fine))
    (P : ℝ) (hP : 0 ≤ P) (m : ℕ) (hBound : landauSiteWeight w z * spc[z]^m * P ≤ M) :
    P ≤ (S.L : ℝ)^m / spc[x]^m * (E[σ] * M / landauSiteWeight w x) := by
  have hNear : y = x ∨ ∃ κ : Fin 4, y = x - unit _ κ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    exact hy.imp id (fun e => ⟨v,e⟩)
  have hWeight := triple_star_weight hRM w hσ hw x y z v μ hNear hz
  have hScale := (retainedHessian_stencil hRM' hx (triple_cubic_star_contains hy) hz).2
  exact triple_scaled_sample w hw.1 (Real.exp_pos _).le hP m hWeight hScale hBound

/-- The derivative of the actual cubic action gradient, with a determining
block weight on the perturbation. -/
theorem retained_triple_weighted_cubic_derivative_of_size (hG : G.LieInput) (D : Set Fine) (U : Cfg)
    (hU : ∀ μ x, U μ x ∈ G.complexified) (hRM : 1 ≤ S.R * S.L ^ S.mM)
    {ε σ m : ℝ} (hε : 0 ≤ ε) (hLε : (S.L : ℝ)^2 * ε ≤ 1 / (48 * Real.sqrt N))
    (hP : ∀ j ≤ S.k, PlaqBound U (S.toDomSeq.Ω j ∩ nearD S D)
      (ε * (a0 S / sp S.L S.k j)^2))
    (hTr : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (A B : Lie[hG]) (hm : 0 < m) (hmSmall : 2 * m ≤ 1 / (48 * Real.sqrt N) / (2 * S.L))
    (hA : landauFieldNorm U (fun _ => 1) A.val ≤ m) (w : Bp S → ℝ) (hσ : 0 ≤ σ) (hw : landauWeightOfRate σ w) :
    let F (A : Lie[hG]) := N0 (aC S) hG U A.val
    let C := 4 * (56 * Real.sqrt N * (S.L : ℝ)^3 + 72 * (S.L : ℝ)^3 + 6 * (512 * N) * (S.L : ℝ)^4)
    landauValueNorm w (-3) (piF1 hG D (fderiv ℂ F A B)) ≤
      4 * Real.sqrt N * C * E[σ] * m * landauFieldNorm U w B.val := by
  intro F C
  let n := landauFieldNorm U w B.val
  have hn : 0 ≤ n := landauFieldNorm_nonneg U _ (fun y => (hw.1 y).le) B.val
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hConst : 0 ≤ 4 * Real.sqrt N * C * E[σ] * m :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hC) (Real.exp_pos _).le) hm.le
  have hRM' : 1 ≤ S.toDomSeq.RM := by rw [toDomSeq_RM]; exact_mod_cast hRM
  have hη : ‖aC S‖ = a0 S := Complex.norm_of_nonneg (a0_pos S).le
  have hSp (j : ℕ) : S.toDomSeq.spacing ‖aC S‖ j = sp S.L S.k j := by
    simp only [hη, Blocks.DomSeq.spacing, toDomSeq_L, sp, a0]
  apply landauValueNorm_le
  intro i x
  rw [neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  let wx := landauSiteWeight w x
  have hxPos : 0 < wx := hw.1 _
  by_cases hx : x ∈ bondsOf D i
  · by_cases hzero : n = 0
    · have hB : B = 0 := by
        apply Subtype.ext
        funext j z
        have hb : landauValueNorm w (-1) B.val ≤ n := le_max_left _ _
        have hs := (landauValue_sample_le w (-1) B.val j z).trans hb
        change landauSiteWeight w z * spc[z]^(-(-1 : ℝ)) * ‖B.val j z‖ ≤ n at hs
        rw [hzero, neg_neg, Real.rpow_one] at hs
        apply norm_eq_zero.1
        exact le_antisymm (nonpos_of_mul_nonpos_right hs (mul_pos (show 0 < landauSiteWeight w z from hw.1 _)
          (vectorBlockSpacing_pos S z))) (norm_nonneg _)
      rw [hB, map_zero, map_zero, Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg hConst (by simpa only [n, hB] using hn)
    have hn' : 0 < n := lt_of_le_of_ne hn (Ne.symm hzero)
    let u := E[σ] * n / wx
    let r := m / u
    have hu : 0 < u := div_pos (mul_pos (Real.exp_pos _) hn') hxPos
    have hr : 0 < r := div_pos hm hu
    let ray (z : ℂ) := A + z • B
    have hRay (z : ℂ) : AnalyticAt ℂ ray z := analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)
    let ev := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fine => Mat) x).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Fine → Mat) i)
    let g (z : ℂ) := ev (F (ray z))
    have hF (Q : Lie[hG]) : AnalyticAt ℂ F Q := analyticAt_N0 (aC S) hG (aC_ne S) hU Q
    have hg (z : ℂ) : AnalyticAt ℂ g z := (ev.analyticAt _).comp (f := fun s => F (ray s))
      ((hF (ray z)).comp (f := ray) (hRay z))
    have hθ (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : m + ‖z‖ * u ≤ 2 * m := by
      have hz' := (le_div_iff₀ hu).mp (mem_ball_zero_iff.1 hz).le
      linarith only [hz']
    have hLoc {v : Fin 4} {y p : Fine} (hy : y ∈ ({x,x - unit _ v} : Finset Fine))
        (hp : p ∈ ({y,y+unit _ v,y+unit _ i,y+unit _ v+unit _ i} : Finset Fine))
        (j : Fin 4) :
        ‖A.val j p‖ ≤ (S.L : ℝ) / spc[x] * m ∧ ‖B.val j p‖ ≤ (S.L : ℝ) / spc[x] * u := by
      have hw₁ := retainedLinearisingWeight_one (S := S) 0 le_rfl
      have hNormA : landauValueNorm (fun _ => 1) (-1) A.val ≤ landauFieldNorm U (fun _ => 1) A.val := le_max_left _ _
      have hNormB : landauValueNorm w (-1) B.val ≤ n := le_max_left _ _
      have hA₀ := (landauValue_sample_le (fun _ => 1) (-1) A.val j p).trans (hNormA.trans hA)
      have hB₀ := (landauValue_sample_le w (-1) B.val j p).trans hNormB
      have h₁ := triple_cubic_star_sample hRM hRM' D x i hx (fun _ => 1) le_rfl hw₁ v y hy p hp
        ‖A.val j p‖ (norm_nonneg _) 1 (by simpa only [neg_neg, Real.rpow_one, pow_one] using hA₀)
      have h₂ := triple_cubic_star_sample hRM hRM' D x i hx w hσ hw v y hy p hp
        ‖B.val j p‖ (norm_nonneg _) 1 (by simpa only [neg_neg, Real.rpow_one, pow_one] using hB₀)
      exact ⟨by simpa only [landauSiteWeight, pow_one, zero_mul, Real.exp_zero, one_mul, div_one] using h₁,
        by simpa only [pow_one] using h₂⟩
    have hDelLoc {v : Fin 4} {y p : Fine} (hy : y ∈ ({x,x - unit _ v} : Finset Fine))
        (hp : p ∈ ({y,y+unit _ v,y+unit _ i,y+unit _ v+unit _ i} : Finset Fine))
        (k j : Fin 4) :
        ‖Dfw (aC S) U k (A.val j) p‖ ≤ (S.L : ℝ)^2 / spc[x]^2 * m ∧
        ‖Dfw (aC S) U k (B.val j) p‖ ≤ (S.L : ℝ)^2 / spc[x]^2 * u := by
      have hw₁ := retainedLinearisingWeight_one (S := S) 0 le_rfl
      let DA (q : Fin 4 × Fin 4) := Dfw (aC S) U q.1 (A.val q.2)
      let DB (q : Fin 4 × Fin 4) := Dfw (aC S) U q.1 (B.val q.2)
      have hNormA : landauValueNorm (fun _ => 1) (-2) DA ≤ landauFieldNorm U (fun _ => 1) A.val := le_max_right _ _
      have hNormB : landauValueNorm w (-2) DB ≤ n := le_max_right _ _
      have hA₀ := (landauValue_sample_le (fun _ => 1) (-2) DA (k,j) p).trans (hNormA.trans hA)
      have hB₀ := (landauValue_sample_le w (-2) DB (k,j) p).trans hNormB
      have hs : spc[p] ^ (-(-2 : ℝ)) = spc[p] ^ (2 : ℕ) := by
        rw [neg_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h₁ := triple_cubic_star_sample hRM hRM' D x i hx (fun _ => 1) le_rfl hw₁ v y hy p hp
        (M := m) ‖DA (k,j) p‖ (norm_nonneg _) 2 (by simpa only [hs] using hA₀)
      have h₂ := triple_cubic_star_sample hRM hRM' D x i hx w hσ hw v y hy p hp
        (M := n) ‖DB (k,j) p‖ (norm_nonneg _) 2 (by simpa only [hs] using hB₀)
      exact ⟨by simpa only [DA, landauSiteWeight, zero_mul, Real.exp_zero, one_mul, div_one] using h₁, h₂⟩
    have hPlaquettes (v : Fin 4) (hvi : v ≠ i) (y : Fine) (hy : y ∈ ({x,x - unit _ v} : Finset Fine))
        (hΩ : ∀ p ∈ ({y,y+unit _ v,y+unit _ i,y+unit _ v+unit _ i} : Finset Fine),
          p ∈ S.toDomSeq.Ω (S.toDomSeq.sc x - 1)) :
        ‖(plaq U v i y : Mat) - 1‖ ≤ ε * (‖aC S‖ / S.toDomSeq.spacing ‖aC S‖ (S.toDomSeq.sc x - 1))^2 := by
      let j := S.toDomSeq.sc x - 1
      have hj : j ≤ S.k := (Nat.sub_le _ _).trans (S.toDomSeq.sc_le x)
      rw [hSp j,hη]
      apply plaqBound_all (by positivity) (hP j hj) v i y
      have hCorner (p : Fine) (hp : p ∈ ({y,y+unit _ v,y+unit _ i,y+unit _ v+unit _ i} : Finset Fine)) :=
        And.intro (hΩ p hp) (retainedHessian_stencil hRM' hx (triple_cubic_star_contains hy) hp).1
      exact ⟨hCorner y (by simp), hCorner _ (by simp), hCorner _ (by simp), hCorner _ (by simp)⟩
    have hBg (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : ‖g z‖ ≤ C * (2*m)^2 / spc[x]^3 := by
      let q := m + ‖z‖ * u
      have hq : 0 ≤ q := by dsimp only [q]; positivity
      have hSpc : S.toDomSeq.spacing ‖aC S‖ (S.toDomSeq.sc x) = spc[x] := by
        rw [hη, Blocks.DomSeq.spacing, toDomSeq_L]
        exact mul_comm _ _
      have hAt := S.toDomSeq.cubic_gradient_at_of_local (aC S) hG (aC_ne S) hRM' U hU hε
        (by simpa only [toDomSeq_L] using hLε) hTr (ray z).val (ray z).property hq
        (by simpa only [toDomSeq_L] using (hθ z hz).trans hmSmall) i x ?_ ?_ hPlaquettes
      · rw [hSpc] at hAt
        change spc[x]^3 * ‖g z‖ ≤ C * q^2 at hAt
        refine (le_div_iff₀ (pow_pos (vectorBlockSpacing_pos S x) 3)).2 ?_
        rw [mul_comm]
        exact hAt.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq (hθ z hz) 2) hC)
      · intro v y hy p hp j
        obtain ⟨ha, hb⟩ := hLoc hy hp j
        rw [hSpc, toDomSeq_L]
        change ‖A.val j p + z • B.val j p‖ ≤ (S.L : ℝ) / spc[x] * q
        have hV : ‖z • B.val j p‖ ≤ ‖z‖ * ((S.L : ℝ) / spc[x] * u) := by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        exact (norm_add_le _ _).trans ((add_le_add ha hV).trans_eq (by dsimp only [q]; ring))
      · intro v y hy p hp k j
        obtain ⟨ha, hb⟩ := hDelLoc hy hp k j
        rw [hSpc, toDomSeq_L]
        have he : Dfw (aC S) U k ((ray z).val j) p =
            Dfw (aC S) U k (A.val j) p + z • Dfw (aC S) U k (B.val j) p := by
          change (D0L (aC S) U (A.val j + z • B.val j)) k p = _
          rw [map_add, map_smul]
          rfl
        rw [he]
        have hV : ‖z • Dfw (aC S) U k (B.val j) p‖ ≤ ‖z‖ * ((S.L : ℝ)^2 / spc[x]^2 * u) := by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        exact (norm_add_le _ _).trans ((add_le_add ha hV).trans_eq (by dsimp only [q]; ring))
    have hd := CauchyBanach.norm_deriv_le_of_ball hr (fun z hz => (hg z).differentiableAt.differentiableWithinAt) hBg
    have hLine : HasDerivAt ray B 0 := by
      simpa only [ray, id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const B).const_add A
    have hFD := (hF A).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine
      (by simp only [ray, zero_smul, add_zero])
    have hDev := ev.hasFDerivAt.comp_hasDerivAt 0 hFD
    have he : deriv g 0 = fderiv ℂ F A B i x := hDev.deriv
    rw [he] at hd
    have hProj : piF1 hG D (fderiv ℂ F A B) i x = piProj hG (fderiv ℂ F A B i x) := by
      change (bondsOf D i).indicator (fun p => piProj hG (fderiv ℂ F A B i p)) x = _
      exact Set.indicator_of_mem hx _
    rw [hProj]
    refine (mul_le_mul_of_nonneg_left (opNorm_proj_le hG _) (by positivity [hxPos,vectorBlockSpacing_pos S x])).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _))
      (by positivity [hxPos,vectorBlockSpacing_pos S x])).trans_eq ?_
    dsimp only [r,u]
    field_simp [hm.ne', hxPos.ne', (vectorBlockSpacing_pos S x).ne']
    dsimp only [wx,n]
    ring
  · have he : piF1 hG D (fderiv ℂ F A B) i x = 0 := by simp [piF1,hx]
    rw [he,norm_zero,mul_zero]
    exact mul_nonneg hConst hn

/-- The weighted cubic gradient derivative on the small supported ball. -/
theorem retained_triple_weighted_cubic_derivative (hG : G.LieInput) (D : Set Fine) (U : Cfg)
    (hU : ∀ μ x, U μ x ∈ G.complexified) (hRM : 1 ≤ S.R * S.L ^ S.mM)
    {ε σ : ℝ} (hε : 0 ≤ ε) (hLε : (S.L : ℝ)^2 * ε ≤ 1 / (48 * Real.sqrt N))
    (hP : ∀ j ≤ S.k, PlaqBound U (S.toDomSeq.Ω j ∩ nearD S D)
      (ε * (a0 S / sp S.L S.k j)^2))
    (hTr : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (A B : Lie[hG]) (hA : 4 * landauFieldNorm U (fun _ => 1) A.val ≤ 1 / (48 * Real.sqrt N) / (2 * S.L))
    (w : Bp S → ℝ) (hσ : 0 ≤ σ) (hw : landauWeightOfRate σ w) :
    let F (A : Lie[hG]) := N0 (aC S) hG U A.val
    let C := 4 * (56 * Real.sqrt N * (S.L : ℝ)^3 + 72 * (S.L : ℝ)^3 + 6 * (512 * N) * (S.L : ℝ)^4)
    landauValueNorm w (-3) (piF1 hG D (fderiv ℂ F A B)) ≤
      4 * Real.sqrt N * C * E[σ] * landauFieldNorm U (fun _ => 1) A.val * landauFieldNorm U w B.val := by
  intro F C
  let r := 1 / (48 * Real.sqrt N) / (2 * (S.L : ℝ))
  let t := landauFieldNorm U (fun _ => 1) A.val
  have hr : 0 < r := by
    have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    dsimp only [r]
    positivity [S.Lpos]
  have ht : 0 ≤ t := landauFieldNorm_nonneg U _ (fun _ => zero_le_one) A.val
  have hNear : t < r / 2 := by linarith only [hA,hr]
  have hBound (m : ℝ) (h₁ : t < m) (h₂ : m < r / 2) :=
    retained_triple_weighted_cubic_derivative_of_size hG D U hU hRM hε hLε hP hTr A B
      (ht.trans_lt h₁) (by linarith only [h₂]) h₁.le w hσ hw
  have hL : Tendsto (fun m : ℝ => 4 * Real.sqrt N * C * E[σ] * m * landauFieldNorm U w B.val)
      (𝓝[>] t) (𝓝 (4 * Real.sqrt N * C * E[σ] * t * landauFieldNorm U w B.val)) :=
    ((continuousAt_const.mul continuousAt_id).mul_const _).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hL ?_
  have hRight : ∀ᶠ m : ℝ in 𝓝[>] t, t < m := self_mem_nhdsWithin
  have hLeft : ∀ᶠ m : ℝ in 𝓝[>] t, m < r / 2 :=
    (show ∀ᶠ m : ℝ in 𝓝 t, m < r / 2 from Iio_mem_nhds hNear).filter_mono nhdsWithin_le_nhds
  filter_upwards [hRight,hLeft] with m h₁ h₂
  exact hBound m h₁ h₂

end

end CoreLean.WalkLocal
