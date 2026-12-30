module

public import CoreLean.WilsonLoop.Core.CellAffineData
public import CoreLean.WilsonLoop.Core.CellFineField
public import CoreLean.WilsonLoop.Core.CellMoments
public import CoreLean.WilsonLoop.Core.CutoffAffineData

/-!
# The second derivative of the cell at the origin at the affine field

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`: the sum of the second derivatives of the terms of the cell at the origin at the affine field with the cut-off is bounded by the moments of the kernel of the cell, up to exponentially small errors. The step "The fine field" (`exists_norm_sum_secondForm_sub_cellSecondForm_le`) leads to the form of the cell at the data of the field, and the step "The data of the affine field" (`IsCellKernel.norm_kernelForm_le_of_affine`) bounds this form.

* `cellSecondForm_eq_kernelForm`: the form of the cell by its kernel.
* `exists_norm_sum_secondForm_cutoffAffine_le`: the bound.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField RetainedGauge RetainedVariational PairConcrete Polarisation
open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The cell at the origin in the torus -/

theorem relCoord_cast {m n : ℕ} (h : m = n) (x : Site m) (i : Fin 4) : relCoord (x.cast h) i = relCoord x i := by
  subst h
  rfl

/-- The sites of the cube at the origin have small coordinates. -/
theorem abs_relCoord_le_of_mem_sites {n : ℕ} [NeZero n] {g : CubeGrid n} (hg : 32 * g.side ≤ n) {x : Site n} (hx : x ∈ g.sites 0) (i : Fin 4) : |relCoord x i| ≤ 1 / 64 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : Blocks.dinf x (g.centre 0) ≤ (g.side - 1) / 2 := mem_siteBox.1 hx
  have h0 : g.centre 0 = 0 := funext fun _ ↦ blockCtr_zero
  have h2 : (x i).valMinAbs.natAbs ≤ (g.side - 1) / 2 := by
    have h3 := (Blocks.cd_le_dinf x (g.centre 0) i).trans h1
    rwa [h0, Pi.zero_apply, sub_zero] at h3
  have h4 : 64 * |(x i).valMinAbs| ≤ n := by
    rw [Int.abs_eq_natAbs]
    omega
  have h5 : 64 * |((x i).valMinAbs : ℝ)| ≤ n := by exact_mod_cast h4
  rw [relCoord, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  linarith only [h5]

/-- A site near the origin and a site which is farther than a quarter of the side have a distance of the order of the side. -/
theorem le_dist_ef_of_relCoord {S : SeqDom} {w x : Site (SequenceAverages.N0 S)} (hw : ∀ i, |relCoord w i| ≤ 1 / 64) (hx : ∃ i, 1 / 4 < |relCoord x i|) : 3 / 16 * (SequenceAverages.N0 S : ℝ) * a0 S ≤ dist (S.ef w) (S.ef x) := by
  have hn : (0 : ℝ) < (SequenceAverages.N0 S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨i, hi⟩ := hx
  have hi' := hw i
  rw [relCoord, abs_div, abs_of_pos hn] at hi hi'
  rw [lt_div_iff₀ hn] at hi
  rw [div_le_iff₀ hn] at hi'
  rw [WalkFamilies.dist_ef_eq]
  refine mul_le_mul_of_nonneg_right ?_ (a0_pos S).le
  have hcd : ∀ u : ZMod (SequenceAverages.N0 S), |((u.valMinAbs : ℤ) : ℝ)| = (Blocks.cd u : ℝ) := fun u ↦ by rw [Blocks.cd, Nat.cast_natAbs, Int.cast_abs]
  have h1 : (Blocks.cd (x i) : ℝ) ≤ Blocks.cd (x i - w i) + Blocks.cd (w i) := by
    have h3 := Blocks.cd_add_le (x i - w i) (w i)
    rw [sub_add_cancel] at h3
    exact_mod_cast h3
  have h2 : (Blocks.cd (x i - w i) : ℝ) ≤ (Blocks.dinf w x : ℝ) := by
    rw [Blocks.dinf_comm]
    exact_mod_cast Blocks.cd_le_dinf x w i
  rw [hcd] at hi hi'
  linarith only [h1, h2, hi, hi', hn]

/-! ### The form of the cell by its kernel -/

variable (N) in
/-- The bilinear form `tr(uv)`. -/
def traceBilin : Mat →ₗ[ℝ] Mat →ₗ[ℝ] ℂ := LinearMap.mk₂ ℝ (fun u v ↦ Matrix.trace (u * v)) (fun u u' v ↦ by rw [add_mul, Matrix.trace_add]) (fun t u v ↦ by rw [smul_mul_assoc, Matrix.trace_smul])
  (fun u v v' ↦ by rw [mul_add, Matrix.trace_add]) fun t u v ↦ by rw [mul_smul_comm, Matrix.trace_smul]

variable (N) in
omit [NeZero N] in
theorem exists_norm_traceBilin_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ u v : Mat, ‖traceBilin N u v‖ ≤ c * ‖u‖ * ‖v‖ := by
  refine ⟨‖LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin N) ℂ ℂ)‖, norm_nonneg _, fun u v ↦ ?_⟩
  refine ((LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin N) ℂ ℂ)).le_opNorm (u * v)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_mul_le u v) (norm_nonneg _)

section Kernel

variable {C : CubeSystem} {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k}

/-- The form of the cell at the origin by its kernel. -/
theorem cellSecondForm_eq_kernelForm {c : ZoneChart C.seqDom P.setting.pair Set.univ (n + 1) hn} {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)} {ρ : ℕ} {Pc : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → ℂ}
    (h : ∀ B₁ B₂, cellSecondForm c E ρ 0 B₁ B₂ = ∑ b, ∑ b', Pc b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat))) (B : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → G.lieCSubmodule P.setting.hG) :
    cellSecondForm c E ρ 0 B B = kernelForm (partialKernel Pc 0) (traceBilin N) (fun μ x ↦ (B (zoneBond C.seqDom P.setting.pair hn x μ) : Mat)) fun μ x ↦ (B (zoneBond C.seqDom P.setting.pair hn x μ) : Mat) := by
  rw [h, ← (zoneBondEquiv C.seqDom P.setting.pair hn).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun μ _ ↦ Eq.trans (sum_congr rfl fun x _ ↦ ?_) sum_comm
  rw [← (zoneBondEquiv C.seqDom P.setting.pair hn).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ν _ ↦ sum_congr rfl fun y _ ↦ ?_
  have e : partialKernel Pc 0 μ ν x y = Pc (zoneBond C.seqDom P.setting.pair hn x μ) (zoneBond C.seqDom P.setting.pair hn y ν) :=
    congrArg₂ (fun x y ↦ Pc (zoneBond C.seqDom P.setting.pair hn x μ) (zoneBond C.seqDom P.setting.pair hn y ν)) (add_zero x) (add_zero y)
  rw [e]
  rfl

end Kernel

/-- **The cell at the origin at the affine field with the cut-off** (Core, the proof of `lem:cell-energy`, "The data of the affine field" and "The fine field"): the sum of the second derivatives of the terms of the cell is at most `a_j⁴ f²` times the bound `τ` of the moments of its kernel, up to errors which are exponentially small in the number `N` of the points of `T^{(j)}` per side of the torus. -/
theorem exists_norm_sum_secondForm_cutoffAffine_le [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (hG : G.LieInput) (L : ℕ) :
    ∃ (Mc : ℕ) (θ : ℝ), 0 < θ ∧ ∀ {βd : ℝ}, 0 < βd → βd < 1 → ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {C : CubeSystem} {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k}, C.L = L → Mc ≤ C.L ^ P.setting.pair.mc → P.setting.pair.βd = βd → 0 < P.setting.pair.P.aV0 →
      32 * C.M ≤ nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) →
      ∀ (c : ZoneChart C.seqDom P.setting.pair Set.univ (n + 1) hn) (E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)) {ρ₀ E₀ κ : ℝ}, HasFieldBounds P.setting.pair hn E.toTermFamily ρ₀ E₀ κ → 0 < ρ₀ → 0 ≤ E₀ → kappaC + 1 ≤ κ →
      ∀ (ρ : ℕ) {x₀ : Site (SequenceAverages.N0 C.seqDom)}, (∀ i, |relCoord x₀ i| ≤ 1 / 16) → ∀ {F : Fin 4 → Fin 4 → Mat} {f : ℝ}, (∀ κ' ν, F κ' ν ∈ G.lie) → (∀ κ' ν, ‖F κ' ν‖ ≤ f) →
      ∀ {Pc : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → ℂ} {Cc δ τ : ℝ}, (∀ B₁ B₂, cellSecondForm c E ρ 0 B₁ B₂ = ∑ b, ∑ b', Pc b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat))) →
        IsCellKernel (partialKernel Pc 0) Cc δ → 0 ≤ δ → (∀ μ κ' ν l, ‖pairMoment (partialKernel Pc 0) μ κ' ν l‖ ≤ τ) →
        ‖∑ p ∈ (C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) 0 ρ, iteratedFDeriv ℂ 2 (fieldTerm P.setting.hG E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (C.emb ((C.cells (n + 1) hn).centre p.1))) 0
            ![formProjL C.seqDom P.setting.hG (cutoffAffineField (a0 C.seqDom) x₀ F), formProjL C.seqDom P.setting.hG (cutoffAffineField (a0 C.seqDom) x₀ F)]‖ ≤
          C₁ * (sp C.seqDom.L C.seqDom.k (n + 1) ^ 4 * f ^ 2) * (E₀ / ρ₀ ^ 2 * (C.M : ℝ) ^ 4 * Real.exp (-(min θ (C.M : ℝ)⁻¹ * (3 / 16 * nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1)))) + τ +
            (((nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) : ℝ) + 2) ^ 3 * (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) : ℝ) ^ 10 * Real.exp (-δ * ((nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) : ℝ) / 2 - 2)) +
              (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) : ℝ) ^ 10 * Real.exp (-δ * ((nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) : ℝ) / 4))) * Cc) := by
  obtain ⟨Mc, θ, hθ, hfine⟩ := exists_norm_sum_secondForm_sub_cellSecondForm_le hsimple hG L
  refine ⟨Mc, θ, hθ, fun {βd} hβ hβ1 ↦ ?_⟩
  obtain ⟨C₁, hC₁, hfine⟩ := hfine hβ hβ1
  obtain ⟨Cb, hCb, hbound⟩ := exists_cutoffAffineField_bounds (N := N)
  obtain ⟨Cd, hCd, hdata⟩ := exists_cutoffAffineField_data (N := N) (G := G)
  obtain ⟨ct, hct, htr⟩ := exists_norm_traceBilin_le N
  refine ⟨72 * C₁ * Cb ^ 2 + ct * (256 + 512 * Cd ^ 2), by positivity, ?_⟩
  intro C P n hn hL hMc hβd haV hM c E ρ₀ E₀ κ h hρ₀ hE₀ hκ ρ x₀ hx₀ F f hFl hF Pc Cc δ τ hPc hker hδ hτ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = sp C.seqDom.L C.seqDom.k (n + 1) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Lattices.sp_pos C.seqDom.Lpos _
  have ha0 : 0 < a0 C.seqDom := a0_pos _
  have hL0 : (0 : ℝ) < (C.seqDom.L : ℝ) ^ (n + 1) := pow_pos (by exact_mod_cast C.seqDom.Lpos) _
  have hsa : s = (C.seqDom.L : ℝ) ^ (n + 1) * a0 C.seqDom := hs
  have hM1 : 1 ≤ C.M := Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos C.eM).ne'
  have hm32 : 32 ≤ m := by rw [hm]; exact (Nat.mul_le_mul_left 32 hM1).trans hM
  have hm1 : (32 : ℝ) ≤ m := by exact_mod_cast hm32
  have hf : 0 ≤ f := (norm_nonneg _).trans (hF 0 0)
  have hN : ((SequenceAverages.N0 C.seqDom : ℕ) : ℝ) = (C.seqDom.L : ℝ) ^ (n + 1) * m := by rw [hm, N0_eq_mul_nn C.seqDom hn]; push_cast; rfl
  have hN32 : 32 ≤ SequenceAverages.N0 C.seqDom := by
    rw [N0_eq_mul_nn C.seqDom hn, ← hm]
    exact hm32.trans (Nat.le_mul_of_pos_left _ (pow_pos C.seqDom.Lpos _))
  have hNa : (SequenceAverages.N0 C.seqDom : ℝ) * a0 C.seqDom = m * s := by rw [hN, hsa]; ring
  obtain ⟨hv, hd1, hd2⟩ := hbound (SequenceAverages.N0 C.seqDom) (by omega) ha0 hx₀ hF
  -- the field, its norm on the domains, and the divergence of its curvature
  obtain ⟨A, hA⟩ : ∃ A, A = cutoffAffineField (a0 C.seqDom) x₀ F := ⟨_, rfl⟩
  have hAlie : ∀ μ x, A μ x ∈ G.lie := fun μ x ↦ by rw [hA]; exact cutoffAffineField_mem_lie hG _ x₀ hFl μ x
  have hAn : ∀ X, xNormF C.seqDom X (n + 1) βd A ≤ Cb * (s ^ 2 * m * f) := fun X ↦ by
    rw [hA]
    refine xNormF_le_of_differences X (n + 1) hβ hβ1 hv hd1 hd2 ?_ ?_ ?_
    · rw [← hs, mul_comm (a0 C.seqDom), hNa]
      exact le_of_eq (by ring)
    · rw [← hs]
      have e : s ^ 2 * ((a0 C.seqDom)⁻¹ * (Cb * (a0 C.seqDom * f))) = Cb * (s ^ 2 * 1 * f) := by field_simp
      rw [e]
      gcongr
      linarith only [hm1]
    · rw [← hs, hN]
      have e : s ^ 2 * ((C.seqDom.L : ℝ) ^ (n + 1) * ((a0 C.seqDom)⁻¹ * (Cb * (a0 C.seqDom * f / ((C.seqDom.L : ℝ) ^ (n + 1) * m))))) = Cb * (s ^ 2 * (1 / m) * f) := by field_simp
      rw [e]
      gcongr
      exact ((div_le_one (by linarith only [hm1])).2 (by linarith only [hm1])).trans (by linarith only [hm1])
  obtain ⟨g', hg'⟩ : ∃ g', g' = hessLin (aC C.seqDom) P.setting.hG (aC_ne C.seqDom) RelativeAverage.oneC A := ⟨_, rfl⟩
  have hg'n : ∀ μ x, ‖g' μ x‖ ≤ 8 * Cb * (f / (m * s)) := fun μ x ↦ by
    rw [hg', hA]
    refine (norm_hessLin_oneC_le_of_differences P.setting.hG (aC_ne C.seqDom) hd2 μ x).trans_eq ?_
    rw [WalkFamilies.norm_aC, hN, hsa]
    field_simp
  have hsupp : ∀ μ x, g' μ x ≠ 0 → ∀ z ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).sites 0), 3 / 16 * (m : ℝ) * sp C.seqDom.L C.seqDom.k (n + 1) ≤ dist (C.emb ((C.cells (n + 1) hn).centre z)) (C.seqDom.ef x) := fun μ x hx z hz ↦ by
    have h1 : ∃ i, 1 / 4 < |relCoord x i| := by
      by_contra! h2
      refine hx ?_
      rw [hg', hA]
      exact hessLin_cutoffAffineField_eq_zero P.setting.hG ha0 (aC_ne C.seqDom) hN32 hx₀ F μ h2
    have h3 : 32 * (C.pi (n + 1) hn).side ≤ C.size := by
      have h4 := N0_eq_mul_nn C.seqDom hn
      rw [C.pi_side, C.size_eq_N0, h4]
      calc 32 * (C.M * C.L ^ (n + 1)) = C.L ^ (n + 1) * (32 * C.M) := by ring
        _ ≤ C.L ^ (n + 1) * nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) := Nat.mul_le_mul_left _ hM
    have h5 : C.emb ((C.cells (n + 1) hn).centre z) = C.seqDom.ef (((C.cells (n + 1) hn).centre z).cast C.size_eq_N0) := by
      rw [show C.seqDom.ef (((C.cells (n + 1) hn).centre z).cast C.size_eq_N0) = C.emb ((((C.cells (n + 1) hn).centre z).cast C.size_eq_N0).cast C.size_eq_N0.symm) from C.pairSeq.ef_eq_emb _, Site.cast_symm_cast]
    rw [h5, mul_assoc, ← hs, ← hNa, ← mul_assoc]
    refine le_dist_ef_of_relCoord (fun i ↦ ?_) h1
    rw [relCoord_cast]
    exact abs_relCoord_le_of_mem_sites h3 (CubeGrid.mem_pointsIn.1 hz) i
  -- the data
  have hBl : ∀ cb, RemainderLink.Lseq (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) RelativeAverage.oneC cb A ∈ G.lieCSubmodule P.setting.hG := fun cb ↦
    G.lie_subset_lieC (G.smul_mem_lie (RetainedUnit.Qseq_oneC_mem_lie P.setting.hG (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) hAlie cb) _)
  obtain ⟨B, hB⟩ : ∃ B : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → G.lieCSubmodule P.setting.hG, ∀ cb, RemainderLink.Lseq (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) RelativeAverage.oneC cb A = (B cb : Mat) :=
    ⟨fun cb ↦ ⟨_, hBl cb⟩, fun _ ↦ rfl⟩
  have hfar := hfine hL hMc hβd haV c E h hρ₀ hE₀ hκ ρ 0 hAlie hB hg' (a := Cb * (s ^ 2 * m * f)) (M := 8 * Cb * (f / (m * s))) (D₀ := 3 / 16 * m) (by positivity) (by positivity) hg'n hsupp fun p _ ↦ hAn _
  obtain ⟨g, H, hH, haff, hBn, hgn⟩ := hdata P.setting.pair hn (hm ▸ hm32) hx₀ hF
  have hB' : ∀ cb, RemainderLink.Lseq (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) RelativeAverage.oneC cb (cutoffAffineField (a0 C.seqDom) x₀ F) = (B cb : Mat) := by
    subst hA
    exact hB
  have hform : ‖cellSecondForm c E ρ 0 B B‖ ≤ ct * (256 * τ * (s ^ 2 * f) ^ 2 + (512 * ((m : ℝ) + 2) ^ 3 * (m : ℝ) ^ 8 * Real.exp (-δ * ((m : ℝ) / 2 - 2)) + 64 * (m : ℝ) ^ 8 * Real.exp (-δ * (m / 4))) * Cc * (Cd * (s ^ 2 * m * f)) ^ 2) := by
    rw [cellSecondForm_eq_kernelForm hPc, hm, hs]
    refine hker.norm_kernelForm_le_of_affine (even_levelNum hn) hδ hct htr hτ hH (fun μ x hx ↦ ?_) (fun μ x ↦ ?_) hgn
    · exact (hB' _).symm.trans (haff μ x hx)
    · exact (le_of_eq (congrArg norm (hB' _).symm)).trans (hBn μ x)
  rw [← hA, ← hm, ← hs]
  rw [← hs] at hfar
  -- the sum of the two bounds
  have hCc : 0 ≤ Cc := hker.nonneg
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans (hτ 0 0 0 0)
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = E₀ / ρ₀ ^ 2 * (C.M : ℝ) ^ 4 * Real.exp (-(min θ (C.M : ℝ)⁻¹ * (3 / 16 * m))) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂, e₂ = (((m : ℝ) + 2) ^ 3 * (m : ℝ) ^ 10 * Real.exp (-δ * ((m : ℝ) / 2 - 2)) + (m : ℝ) ^ 10 * Real.exp (-δ * ((m : ℝ) / 4))) * Cc := ⟨_, rfl⟩
  have he₁0 : 0 ≤ e₁ := by rw [he₁]; positivity
  have he₂0 : 0 ≤ e₂ := by rw [he₂]; positivity
  have hsf : 0 ≤ s ^ 4 * f ^ 2 := by positivity
  have hfar' : C₁ * (E₀ / ρ₀ ^ 2) * (C.M : ℝ) ^ 4 * Real.exp (-(min θ (C.M : ℝ)⁻¹ * (3 / 16 * m))) * (s ^ 3 * (8 * Cb * (f / (m * s))) * (Cb * (s ^ 2 * m * f) + s ^ 3 * (8 * Cb * (f / (m * s))))) ≤ 72 * C₁ * Cb ^ 2 * (s ^ 4 * f ^ 2) * e₁ := by
    have h1 : s ^ 3 * (8 * Cb * (f / (m * s))) * (Cb * (s ^ 2 * m * f) + s ^ 3 * (8 * Cb * (f / (m * s)))) = 8 * Cb ^ 2 * (s ^ 4 * f ^ 2) * (1 + 8 / (m : ℝ) ^ 2) := by
      field_simp
    have h2 : 8 / (m : ℝ) ^ 2 ≤ 8 := div_le_self (by norm_num) (one_le_pow₀ (by linarith only [hm1]))
    rw [h1]
    calc C₁ * (E₀ / ρ₀ ^ 2) * (C.M : ℝ) ^ 4 * Real.exp (-(min θ (C.M : ℝ)⁻¹ * (3 / 16 * m))) * (8 * Cb ^ 2 * (s ^ 4 * f ^ 2) * (1 + 8 / (m : ℝ) ^ 2))
        = 8 * C₁ * Cb ^ 2 * (s ^ 4 * f ^ 2) * e₁ * (1 + 8 / (m : ℝ) ^ 2) := by rw [he₁]; ring
      _ ≤ 8 * C₁ * Cb ^ 2 * (s ^ 4 * f ^ 2) * e₁ * 9 := mul_le_mul_of_nonneg_left (by linarith only [h2]) (by positivity)
      _ = 72 * C₁ * Cb ^ 2 * (s ^ 4 * f ^ 2) * e₁ := by ring
  have hform' : ct * (256 * τ * (s ^ 2 * f) ^ 2 + (512 * ((m : ℝ) + 2) ^ 3 * (m : ℝ) ^ 8 * Real.exp (-δ * ((m : ℝ) / 2 - 2)) + 64 * (m : ℝ) ^ 8 * Real.exp (-δ * (m / 4))) * Cc * (Cd * (s ^ 2 * m * f)) ^ 2) ≤ ct * (s ^ 4 * f ^ 2) * (256 * τ + 512 * Cd ^ 2 * e₂) := by
    have h1 : ct * (s ^ 4 * f ^ 2) * (256 * τ + 512 * Cd ^ 2 * e₂) - ct * (256 * τ * (s ^ 2 * f) ^ 2 + (512 * ((m : ℝ) + 2) ^ 3 * (m : ℝ) ^ 8 * Real.exp (-δ * ((m : ℝ) / 2 - 2)) + 64 * (m : ℝ) ^ 8 * Real.exp (-δ * (m / 4))) * Cc * (Cd * (s ^ 2 * m * f)) ^ 2) =
        448 * ct * (s ^ 4 * f ^ 2) * Cd ^ 2 * ((m : ℝ) ^ 10 * Real.exp (-δ * (m / 4)) * Cc) := by rw [he₂]; ring
    have h2 : 0 ≤ 448 * ct * (s ^ 4 * f ^ 2) * Cd ^ 2 * ((m : ℝ) ^ 10 * Real.exp (-δ * (m / 4)) * Cc) := by positivity
    linarith only [h1, h2]
  rw [← he₁, ← he₂]
  have htri := (norm_sub_norm_le _ _).trans (hfar.trans hfar')
  have h3 := hform.trans hform'
  have h4 : 0 ≤ ct * (s ^ 4 * f ^ 2) * (256 * e₁ + 256 * e₂) + 72 * C₁ * Cb ^ 2 * (s ^ 4 * f ^ 2) * (τ + e₂) + ct * (s ^ 4 * f ^ 2) * (512 * Cd ^ 2 * (e₁ + τ)) := by positivity
  have h5 : (72 * C₁ * Cb ^ 2 + ct * (256 + 512 * Cd ^ 2)) * (s ^ 4 * f ^ 2) * (e₁ + τ + e₂) = 72 * C₁ * Cb ^ 2 * (s ^ 4 * f ^ 2) * e₁ + ct * (s ^ 4 * f ^ 2) * (256 * τ + 512 * Cd ^ 2 * e₂) +
      (ct * (s ^ 4 * f ^ 2) * (256 * e₁ + 256 * e₂) + 72 * C₁ * Cb ^ 2 * (s ^ 4 * f ^ 2) * (τ + e₂) + ct * (s ^ 4 * f ^ 2) * (512 * Cd ^ 2 * (e₁ + τ))) := by ring
  rw [h5]
  linarith only [htri, h3, h4]

end CoreLean.WilsonLoop

end
