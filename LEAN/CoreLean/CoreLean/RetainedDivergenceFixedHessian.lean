module

public import CoreLean.RetainedCubicGradient
public import CoreLean.RetainedLandauDivergenceInverse

@[expose] public section

/-! The regional order-minus-three estimate for the curvature part of the Hessian. -/

namespace CoreLean.WalkLocal

open Lattices LatticePaths SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds RetainedVariational
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "spc[" x "]" => vectorBlockSpacing S x

theorem retainedHessian_stencil {D : Set Fine} {μ u v : Fin 4} {x y z : Fine}
    (hRM : 1 ≤ S.toDomSeq.RM) (hx : x ∈ bondsOf D μ) (hc : Contains u v y μ x)
    (hz : z ∈ ({y,y + unit _ u,y + unit _ v,y + unit _ u + unit _ v} : Finset Fine)) :
    z ∈ nearD S D ∧ S.toDomSeq.sc x ≤ S.toDomSeq.sc z + 1 := by
  have hOne (ν : Fin 4) (hy : y = x ∨ y + unit _ ν = x)
      (hz : z ∈ ({y,y + unit _ ν,y + unit _ μ,y + unit _ ν + unit _ μ} : Finset Fine)) :
      z ∈ nearD S D ∧ S.toDomSeq.sc x ≤ S.toDomSeq.sc z + 1 := by
    have hy' : y ∈ ({x,x - unit _ ν} : Finset Fine) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact hy.imp_right eq_sub_of_add_eq
    exact ⟨retained_cubic_stencil_nearD S hx hy' hz, S.toDomSeq.near hRM (star_near x μ ν hy' hz)⟩
  rcases hc with ⟨rfl,hy⟩ | ⟨rfl,hy⟩
  · apply hOne v hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz ⊢
    rw [add_right_comm y (unit _ v) (unit _ u)]
    tauto
  · exact hOne u (hy.symm) hz

/-- The retained curvature correction to the covariant curl Hessian
has order minus three under the collar plaquette estimate. -/
theorem retainedDivergence_regional_hessian_at_of_local (hG : G.LieInput) (D : Set Fine)
    (U : Cfg) (hRM : 1 ≤ S.toDomSeq.RM)
    {ε : ℝ} (hε : 0 ≤ ε) (hεh : ε ≤ 1 / 2)
    (hP : ∀ j ≤ S.k, PlaqBound U (S.toDomSeq.Ω j ∩ nearD S D)
      (ε * (a0 S / sp S.L S.k j)^2))
    (hTr : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) (A : Forms)
    (μ : Fin 4) (x : Fine) (hx : x ∈ bondsOf D μ) {M : ℝ} (hM : 0 ≤ M)
    (hAz : ∀ (u v : Fin 4) (y : Fine), Contains u v y μ x → ∀ z : Fine,
      z ∈ ({y,y + unit _ u,y + unit _ v,y + unit _ u + unit _ v} : Finset Fine) →
      ∀ i : Fin 4, ‖A i z‖ ≤ (S.L : ℝ) / spc[x] * M) :
    spc[x]^3 * ‖piF1 hG D (hessOp' (aC S) hG U A) μ x‖ ≤
      (252 * (N : ℝ) * Real.sqrt N * Real.sqrt N * (S.L : ℝ)^3 * ε) * M := by
  have hη : ‖aC S‖ = a0 S := Complex.norm_of_nonneg (a0_pos S).le
  have hSp (j : ℕ) : S.toDomSeq.spacing ‖aC S‖ j = sp S.L S.k j := by
    simp only [hη,Blocks.DomSeq.spacing,toDomSeq_L,sp,a0]
  let j := S.toDomSeq.sc x - 1
  let a := a0 S
  let s := spc[x]
  let t := sp S.L S.k j
  let ω := ε * (a / t)^2
  let m := (S.L : ℝ) / s * M
  have ha := a0_pos S
  have hSpPos := vectorBlockSpacing_pos S x
  have ht := Lattices.sp_pos (k := S.k) S.Lpos j
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hj : j ≤ S.k := (Nat.sub_le _ _).trans (S.toDomSeq.sc_le x)
  have hs' : S.toDomSeq.spacing ‖aC S‖ (S.toDomSeq.sc x) = s := by
    rw [hη,Blocks.DomSeq.spacing,toDomSeq_L]
    exact mul_comm _ _
  have hat : a ≤ t := by
    change a ≤ (S.L : ℝ)^j * a
    exact le_mul_of_one_le_left ha.le (one_le_pow₀ hL)
  have hω : ω ≤ 1 / 2 := by
    have h := pow_le_pow_left₀ (div_nonneg ha.le ht.le) ((div_le_one ht).2 hat) 2
    exact (mul_le_mul_of_nonneg_left h hε).trans (by simpa only [one_pow,mul_one] using hεh)
  have hP' (u v : Fin 4) (y : Fine) (huv : u < v) (hc : Contains u v y μ x) :
      ‖(plaq U u v y : Mat) - 1‖ ≤ 1 / 2 ∧ hs ((plaq U u v y : Mat) - 1) ≤ ω := by
    have hm (z : Fine) (hz : z ∈ ({y,y + unit _ u,y + unit _ v,y + unit _ u + unit _ v} : Finset Fine)) :
        z ∈ S.toDomSeq.Ω j ∩ nearD S D := by
      have h := retainedHessian_stencil hRM hx hc hz
      exact ⟨(S.toDomSeq.mem_iff z j).2 (by have := h.2; dsimp only [j]; omega),h.1⟩
    have h := hP j hj u v y (ne_of_lt huv) ⟨hm y (by simp),hm _ (by simp),hm _ (by simp),hm _ (by simp)⟩
    exact ⟨h.trans hω,(hs_le_opNorm (NeZero.pos N) _).trans h⟩
  have h := norm_hessOp'_le (aC S) hG (aC_ne S) (SFBounds.one_lt_NF S) U A μ x hP'
    (fun u v y _ _ Z => ⟨hTr u y Z,hTr v y Z⟩)
    (fun u v y _ hc => ⟨hAz u v y hc _ (by simp) u,hAz u v y hc _ (by simp) v,
      hAz u v y hc _ (by simp) u,hAz u v y hc _ (by simp) v⟩)
  have hst : s ≤ (S.L : ℝ) * t := by
    change s ≤ (S.L : ℝ) * sp S.L S.k j
    rw [← hs',← hSp j,← toDomSeq_L]
    exact S.toDomSeq.spacing_le (by rw [hη]; exact ha) (by dsimp only [j]; omega)
  have hq : a / t ≤ (S.L : ℝ) * (a / s) := by
    apply (div_le_iff₀ ht).2
    rw [mul_comm (S.L : ℝ), mul_assoc, div_mul_eq_mul_div]
    exact (le_div_iff₀ hSpPos).2 (mul_le_mul_of_nonneg_left hst ha.le)
  have hω' : ω ≤ ε * ((S.L : ℝ) * (a / s))^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg ha.le ht.le) hq 2) hε
  have hproj : piF1 hG D (hessOp' (aC S) hG U A) μ x = piProj hG (hessOp' (aC S) hG U A μ x) := by
    change (bondsOf D μ).indicator (fun z => piProj hG (hessOp' (aC S) hG U A μ z)) x = _
    rw [Set.indicator_of_mem hx]
  rw [hproj]
  rw [hη] at h
  calc
    _ ≤ s^3 * (Real.sqrt N * ‖hessOp' (aC S) hG U A μ x‖) :=
      mul_le_mul_of_nonneg_left (opNorm_proj_le hG _) (by positivity)
    _ ≤ s^3 * (Real.sqrt N * (252 * ((N : ℝ) * Real.sqrt N) * (a^2)⁻¹ * ω * m)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) (by positivity)
    _ ≤ s^3 * (Real.sqrt N * (252 * ((N : ℝ) * Real.sqrt N) * (a^2)⁻¹ *
        (ε * ((S.L : ℝ) * (a / s))^2) * m)) := by gcongr
    _ = _ := by
      have ha' : a ≠ 0 := ha.ne'
      have hs' : s ≠ 0 := hSpPos.ne'
      dsimp only [m]
      field_simp [ha',hs'] <;> ring

/-- The regional curvature bound in the global fine norm. -/
theorem retainedDivergence_regional_hessian_value (hG : G.LieInput) (D : Set Fine)
    (U : Cfg) (hRM : 1 ≤ S.toDomSeq.RM)
    {ε : ℝ} (hε : 0 ≤ ε) (hεh : ε ≤ 1 / 2)
    (hP : ∀ j ≤ S.k, PlaqBound U (S.toDomSeq.Ω j ∩ nearD S D)
      (ε * (a0 S / sp S.L S.k j)^2))
    (hTr : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) (A : Forms) :
    landauValueNorm (fun _ => 1) (-3) (piF1 hG D (hessOp' (aC S) hG U A)) ≤
      (252 * (N : ℝ) * Real.sqrt N * Real.sqrt N * (S.L : ℝ)^3 * ε) *
        landauFieldNorm U (fun _ => 1) A := by
  let n := landauFieldNorm U (fun _ => 1) A
  have hn : 0 ≤ n := landauFieldNorm_nonneg U _ (fun _ => zero_le_one) A
  have hη : ‖aC S‖ = a0 S := Complex.norm_of_nonneg (a0_pos S).le
  apply landauValueNorm_le
  intro μ x
  rw [show landauSiteWeight (fun _ => 1) x = 1 from rfl,one_mul,neg_neg,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  by_cases hx : x ∈ bondsOf D μ
  · apply retainedDivergence_regional_hessian_at_of_local hG D U hRM hε hεh hP hTr A μ x hx hn
    intro u v y hc z hz i
    have hs' : S.toDomSeq.spacing ‖aC S‖ (S.toDomSeq.sc x) = spc[x] := by
      rw [hη,Blocks.DomSeq.spacing,toDomSeq_L]
      exact mul_comm _ _
    have h := S.toDomSeq.local_of_weighted (aC S) (aC_ne S) (retainedHessian_stencil hRM hx hc hz).2
      1 (norm_nonneg (A i z)) (by simpa only [pow_one] using S.toDomSeq.normStar_A (aC S) U A i z)
    simpa only [pow_one,toDomSeq_L,hs',retained_cubic_field_norm] using h
  · have hProj : piF1 hG D (hessOp' (aC S) hG U A) μ x = 0 := by simp [piF1,hx]
    rw [hProj,norm_zero,mul_zero]
    positivity

end

end CoreLean.WalkLocal
