module

public import CoreLean.WilsonLoop.Core.LandauLiftMinimiser

/-!
# A field and the minimal field of its averages at the trivial configuration

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The fine field": let `X` be a field with values in `𝔤^c`, `H(1)` the minimiser and `G(1)` the Green operator of the trivial configuration (`thm:landau-operators`). Then `X - H(1)Q(1)X` is a gradient plus the response `G(1)f - H(1)Q(1)G(1)f` of the source `f = ∂^*∂X`. Indeed `X = G(1)Δ_𝖺X`, where `Δ_𝖺X = f + ∂R∂^*X + Q^*𝖺QX`;
the second term gives the gradient `∂G'R∂^*X`, whose averages vanish, and `H(1)Q(1)G(1)Q^* = G(1)Q^*`. So the difference decays from the set where the source is not zero, by the bounds of the kernels of the two operators, and no bound of `R` is needed.

* `Qseq_oneC_mem_lieC`: the averages of a field with values in `𝔤^c`.
* `LandauOperatorsConstants.HoldsAt.exists_sub_dirichletHpi_oneC_eq`: the identity.
* `LandauOperatorsConstants.HoldsAt.exists_sub_eq_of_isMinimal`: the same with a field `w` of least energy among the fields with values in `𝔤` and the averages of `X` in place of `H(1)Q(1)X`. So the direction in which the minimiser moves with its data is known up to a gradient, whatever its gauge.
-/

@[expose] public section

open Filter
open scoped Topology Matrix Matrix.Norms.L2Operator ComplexStarModule

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex WalkLocal BlockFormDirichlet GaugeGroup PairConcrete SequenceOperators SFBounds ConcretePairing SequenceSymmetry

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)

omit [NeZero N] in
/-- The averages at the trivial configuration of a field with values in `𝔤^c` have values in `𝔤^c`. -/
theorem Qseq_oneC_mem_lieC (hG : G.LieInput) (S : SeqDom) {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ z, A μ z ∈ G.lieC) (c : LBond S) :
    Qseq S (fun _ ↦ True) logM RelativeAverage.oneC A c ∈ G.lieC := by
  have h1 : A = (fun μ z ↦ (ℜ (A μ z) : Mat)) + Complex.I • (fun μ z ↦ (ℑ (A μ z) : Mat) : Form1 N (SequenceAverages.N0 S)) :=
    funext fun μ ↦ funext fun z ↦ (realPart_add_I_smul_imaginaryPart _).symm
  rw [h1, map_add, map_smul]
  exact (G.lieCSubmodule hG).add_mem (lie_subset_lieC (RetainedUnit.Qseq_oneC_mem_lie hG S (fun μ z ↦ realPart_mem_lie (hA μ z)) c)) ((G.lieCSubmodule hG).smul_mem _ (lie_subset_lieC (RetainedUnit.Qseq_oneC_mem_lie hG S (fun μ z ↦ imaginaryPart_mem_lie (hA μ z)) c)))

/-- **The response with zero averages** `P = G(1) - H(1)Q(1)G(1)`: the values of `G(1)` and `H(1)` are in `𝔤^c`, `P` is symmetric, and `Q(1)P = 0`. -/
theorem LandauOperatorsConstants.HoldsAt.landauResponse_facts {K : LandauOperatorsConstants} {hG : G.LieInput} {S : SeqDom} {γ : ℝ} (hK : K.HoldsAt hG S RelativeAverage.oneC γ) :
    (∀ (A : Form1 N (SequenceAverages.N0 S)) μ x, dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ A μ x ∈ G.lieC) ∧
      (∀ (ν : LBond S → Mat) μ x, dirichletHpi hG Set.univ RelativeAverage.oneC 0 ν μ x ∈ G.lieC) ∧
      (∀ A : Form1 N (SequenceAverages.N0 S), Qseq S (fun _ ↦ True) logM RelativeAverage.oneC ((dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ A) - dirichletHpi hG Set.univ RelativeAverage.oneC 0 (Qseq S (fun _ ↦ True) logM RelativeAverage.oneC ((dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ A)))) = 0) ∧
      ∀ A B : Form1 N (SequenceAverages.N0 S), pairForm1 (aC S) ((dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ A) - dirichletHpi hG Set.univ RelativeAverage.oneC 0 (Qseq S (fun _ ↦ True) logM RelativeAverage.oneC ((dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ A)))) B = pairForm1 (aC S) A ((dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ B) - dirichletHpi hG Set.univ RelativeAverage.oneC 0 (Qseq S (fun _ ↦ True) logM RelativeAverage.oneC ((dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ B)))) := by
  classical
  rw [LandauOperatorsConstants.HoldsAt, RelativeAverage.oneC_eq_one, current_one, ← RelativeAverage.oneC_eq_one] at hK
  simp only [RetainedLandauOperatorsAt, RetainedUnit.moveC_truncD_zero S Set.univ] at hK
  obtain ⟨⟨-, -, -, hY, -⟩, -, -, hQH, hcl⟩ := hK
  obtain ⟨-, -, -, -, hsym⟩ := hcl (by rw [RelativeAverage.oneC_eq_one, current_one])
  have hFs := (hsym fun _ _ ↦ G.carrier.one_mem).1 _ (Set.mem_insert _ _)
  -- notation
  obtain ⟨F, hF⟩ : ∃ F, F = dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Qseq S (fun _ ↦ True) logM (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) := ⟨_, rfl⟩
  obtain ⟨Qs, hQs⟩ : ∃ Qs, Qs = QseqStar S (fun _ ↦ True) logM (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = retainedLayerInverseL hG Set.univ (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) F := ⟨_, rfl⟩
  have hH : ∀ ν, dirichletHpi hG Set.univ RelativeAverage.oneC 0 ν = F (Qs (I ν)) := fun ν ↦ by rw [hF, hQs, hI, hF]; rfl
  -- the pairings
  have hQs' : ∀ μ A, pairForm1 (aC S) (Qs μ) A = pairLB S N μ (Q A) := fun μ A ↦ by rw [hQs, hQ]; exact QseqStar_spec S _ _ _ μ A
  have hIs : ∀ ν η, pairLB S N (I ν) η = pairLB S N ν (I η) := fun ν η ↦ by
    rw [hI]
    exact retainedLayerInverseL_symm hG Set.univ _ F (hF ▸ hY) (hF ▸ hFs) ν η
  have hFs' : ∀ A B, pairForm1 (aC S) (F A) B = pairForm1 (aC S) A (F B) := hF ▸ hFs
  -- the averages of a response have values in `𝔤^c`, and `Q F Q^* I` is the identity on them
  have hFlie : ∀ A μ x, F A μ x ∈ G.lieC := fun A μ x ↦ by
    have h1 : piF1 hG (S.ef ⁻¹' Set.univ) (F A) = F A := by
      rw [hF]
      exact CompressedInverse.P_cinv (piF1_idem hG _) A
    rw [← h1]
    exact QLieC.piF1_mem hG _ _ _ _
  have hm : ∀ c : LBond S, c ∈ retainedLayerBonds S Set.univ := fun c ↦ ⟨trivial, trivial⟩
  have hext : ∀ ν : LBond S → Mat, extendLayerData S (ΩD := Set.univ) (fun c ↦ ν c.val) = ν := fun ν ↦ funext fun c ↦ by
    simp only [extendLayerData, dite_eq_left (hm c)]
  have hMI : ∀ A, Q (F (Qs (I (Q (F A))))) = Q (F A) := fun A ↦ by
    have hlie : ∀ c, Q (F A) c ∈ G.lieC := fun c ↦ by
      rw [hQ]
      exact Qseq_oneC_mem_lieC hG S (hFlie A) c
    have h1 := hQH (fun c ↦ Q (F A) c.val) fun c ↦ hlie c.val
    rw [hext] at h1
    funext c
    rw [← hH, hQ]
    rw [hQ] at h1
    exact (h1 ⟨c, hm c⟩).1
  refine ⟨fun A μ x ↦ hF ▸ hFlie A μ x, fun ν μ x ↦ ?_, fun A ↦ ?_, fun A B ↦ ?_⟩
  · rw [hH]
    exact hFlie _ μ x
  · rw [← hF, ← hQ, hH, map_sub, hMI, sub_self]
  · rw [← hF, ← hQ, hH, hH, map_sub, map_sub, LinearMap.sub_apply, hFs', hFs', hQs', hIs, pairLB_symm, ← hQs', pairForm1_symm (aC S) _ (F A), hFs']

/-- **A field and the minimal field of its averages** (Core, the proof of `lem:cell-energy`, "The fine field"): `X - H(1)Q(1)X = ∂λ + G(1)f - H(1)Q(1)G(1)f` with `f = ∂^*∂X`, for a field `X` with values in `𝔤^c`. -/
theorem LandauOperatorsConstants.HoldsAt.exists_sub_dirichletHpi_oneC_eq {K : LandauOperatorsConstants} {hG : G.LieInput} {S : SeqDom} {γ : ℝ} (hK : K.HoldsAt hG S RelativeAverage.oneC γ) {X : Form1 N (SequenceAverages.N0 S)} (hX : ∀ μ x, X μ x ∈ G.lieC) :
    ∃ l : Form0 N (SequenceAverages.N0 S), (∀ x, l x ∈ G.lieC) ∧
      X - dirichletHpi hG Set.univ RelativeAverage.oneC 0 (Qseq S (fun _ ↦ True) logM RelativeAverage.oneC X) =
        D0L (aC S) RelativeAverage.oneC l +
          (dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ (hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC X) -
            dirichletHpi hG Set.univ RelativeAverage.oneC 0 (Qseq S (fun _ ↦ True) logM RelativeAverage.oneC (dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ (hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC X)))) := by
  classical
  have hK' := hK
  rw [LandauOperatorsConstants.HoldsAt, RelativeAverage.oneC_eq_one, current_one, ← RelativeAverage.oneC_eq_one] at hK
  simp only [RetainedLandauOperatorsAt, RetainedUnit.moveC_truncD_zero S Set.univ] at hK
  obtain ⟨⟨-, hT, -⟩, -, -, -, hcl⟩ := hK
  obtain ⟨-, -, ⟨hFD, -, hQFD, -⟩, -, -⟩ := hcl (by rw [RelativeAverage.oneC_eq_one, current_one])
  -- notation
  obtain ⟨F, hF⟩ : ∃ F, F = dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Qseq S (fun _ ↦ True) logM (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) := ⟨_, rfl⟩
  obtain ⟨Qs, hQs⟩ : ∃ Qs, Qs = QseqStar S (fun _ ↦ True) logM (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = retainedLayerInverseL hG Set.univ (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) F := ⟨_, rfl⟩
  have hH : ∀ ν, dirichletHpi hG Set.univ RelativeAverage.oneC 0 ν = F (Qs (I ν)) := fun ν ↦ by rw [hF, hQs, hI, hF]; rfl
  have hPX : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lieC) → piF1 hG (S.ef ⁻¹' Set.univ) A = A := fun A hA ↦ piF1_univ_lieC hG hA
  -- `H Q F Q^* = F Q^*`
  have hkey : ∀ μ, F (Qs (I (Q (F (Qs μ))))) = F (Qs μ) := fun μ ↦ by
    refine (sub_eq_zero.1 ((pairForm1_nondegenerate (N := N) (a0_pos S)).1 _ fun A ↦ ?_)).symm
    obtain ⟨-, -, hQ0, hsymm⟩ := hK'.landauResponse_facts
    have h1 := hsymm (Qs μ) A
    have h2 := hQ0 A
    rw [← hF, ← hQ, hH] at h1
    rw [← hF, ← hQ] at h2
    refine h1.trans ?_
    rw [hQs, QseqStar_spec, ← hQ, h2, map_zero]
  -- the field as a response
  have hres : F ((DeltaAD S hG (fun _ ↦ True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' Set.univ) (aC_ne S) - dirichletDeltaPi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩) X) = X := by
    have h1 := CompressedInverse.cinv_T_P (piF1_idem hG _) hT X
    rw [hPX X hX] at h1
    rw [hF]
    exact h1
  rw [RetainedUnit.dirichletDeltaPi_zero hG S _ rfl, sub_zero] at hres
  have hm : ∀ c : LBond S, c ∈ retainedLayerBonds S Set.univ := fun c ↦ ⟨trivial, trivial⟩
  -- the directions along the gauge orbits
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = RsD S hG (fun _ ↦ True) logM (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) 1 (S.ef ⁻¹' Set.univ) (Ds1L (aC S) RelativeAverage.oneC X) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Gp S hG (fun _ ↦ True) logM (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) 1 (S.ef ⁻¹' Set.univ) φ := ⟨_, rfl⟩
  have hPu : piF0 hG (S.ef ⁻¹' Set.univ) u = u := by
    rw [hu]
    exact CompressedInverse.P_cinv (piF0_idem hG _) φ
  have hPφ : piF0 hG (S.ef ⁻¹' Set.univ) φ = φ := by
    rw [hφ, RsD, CompressedInverse.Rop, LinearMap.sub_apply, map_sub, piF0_idem, CompressedInverse.Xop_apply]
    congr 1
    exact CompressedInverse.P_cinv (piF0_idem hG _) _
  have hulie : ∀ x, u x ∈ G.lieC := fun x ↦ by
    rw [← hPu]
    change (S.ef ⁻¹' Set.univ).indicator (fun z ↦ piProj hG (u z)) x ∈ _
    rw [Set.indicator_of_mem (show x ∈ S.ef ⁻¹' Set.univ from trivial)]
    exact proj_mem hG _
  have hDlie : ∀ {v : Form0 N (SequenceAverages.N0 S)}, (∀ x, v x ∈ G.lieC) → ∀ μ x, D0L (aC S) RelativeAverage.oneC v μ x ∈ G.lieC := fun {v} hv μ x ↦ by
    change (aC S)⁻¹ • (Ad (1 : Matˣ) (v _) - v x) ∈ _
    rw [Ad_one]
    exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem (hv _) (hv _))
  have hFP : ∀ A, F (piF1 hG (S.ef ⁻¹' Set.univ) A) = F A := fun A ↦ by
    rw [hF]
    exact CompressedInverse.cinv_P (piF1_idem hG _) A
  have hdir : F (D0L (aC S) RelativeAverage.oneC φ) = D0L (aC S) RelativeAverage.oneC u := by
    have h1 : F (piF1 hG (S.ef ⁻¹' Set.univ) (D0L (aC S) RelativeAverage.oneC (piF0 hG (S.ef ⁻¹' Set.univ) φ))) = piF1 hG (S.ef ⁻¹' Set.univ) (D0L (aC S) RelativeAverage.oneC (piF0 hG (S.ef ⁻¹' Set.univ) u)) := by
      rw [hF, hu, hφ]
      exact LinearMap.congr_fun hFD _
    rwa [hFP, hPφ, hPu, hPX _ (hDlie hulie)] at h1
  have hQdir : Q (D0L (aC S) RelativeAverage.oneC u) = 0 := by
    funext c
    have h1 : retainedLayerExtendL Set.univ (piFun hG (retainedLayerBonds S Set.univ) (retainedLayerRestrictL Set.univ (Q (piF1 hG (S.ef ⁻¹' Set.univ) (F (piF1 hG (S.ef ⁻¹' Set.univ) (D0L (aC S) RelativeAverage.oneC (piF0 hG (S.ef ⁻¹' Set.univ) φ)))))))) = 0 := by
      rw [hF, hQ, hφ]
      exact LinearMap.congr_fun hQFD _
    rw [hFP, hPφ, hdir, hPX _ (hDlie hulie), retainedLayerExtendL_eq] at h1
    have h2 := congrFun h1 c
    simp only [extendLayerData, dite_eq_left (hm c)] at h2
    have h3 : piProj hG (Q (D0L (aC S) RelativeAverage.oneC u) c) = 0 := h2
    rwa [RelativeAverage.piProj_self hG (by rw [hQ]; exact Qseq_oneC_mem_lieC hG S (hDlie hulie) c)] at h3
  -- the sum
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = mulW (fun c : LBond S ↦ ((1 : ℝ) : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) (Q X) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC X := ⟨_, rfl⟩
  have hsum : F f + D0L (aC S) RelativeAverage.oneC u + F (Qs μ) = X := by
    rw [← hdir, ← map_add, ← map_add]
    refine Eq.trans (congrArg F ?_) hres
    rw [hf, hφ, hμ, hQs, hQ]
    rfl
  refine ⟨u, hulie, ?_⟩
  rw [← hF, ← hQ, ← hf, hH, hH]
  have hQX : Q X = Q (F f) + Q (F (Qs μ)) := by
    conv_lhs => rw [← hsum]
    rw [map_add, map_add, hQdir, add_zero]
  rw [hQX, map_add, map_add, map_add, hkey]
  conv_lhs => rw [← hsum]
  abel

/-- The Hessian at the trivial configuration is symmetric. -/
theorem pairForm1_hessLin_oneC_symm (hG : G.LieInput) {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0) (d w : Form1 N n) :
    pairForm1 a d (hessLin a hG ha RelativeAverage.oneC w) = pairForm1 a w (hessLin a hG ha RelativeAverage.oneC d) := by
  rw [RetainedUnit.pair_hessLin_oneC, RetainedUnit.pair_hessLin_oneC]
  unfold pair2 pair0
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ntr, ntr, Matrix.trace_mul_comm]
  · rfl

/-- The energy of a sum at the trivial configuration. -/
theorem curvEnergy_add_smul (hG : G.LieInput) {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0) (w d : Form1 N n) (t : ℂ) :
    curvEnergy a (w + t • d) = curvEnergy a w + 2 * t * pairForm1 a w (hessLin a hG ha RelativeAverage.oneC d) + t ^ 2 * curvEnergy a d := by
  have h (A : Form1 N n) : curvEnergy a A = pairForm1 a A (hessLin a hG ha RelativeAverage.oneC A) := by
    rw [RetainedUnit.pair_hessLin_oneC, curvEnergy, pair2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases hμν : μ < ν
    · simp only [if_pos hμν, pair0, pow_two]
    · simp only [if_neg hμν, Finset.sum_const_zero]
  have hs := pairForm1_hessLin_oneC_symm hG ha d w
  rw [h, h w, h d]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs]
  ring

/-- **A field and a field of least energy with its averages**: let `w` have values in `𝔤` and the least energy `⟨∂w, ∂w⟩` among the fields with values in `𝔤` and the same averages. For a field `X` with values in `𝔤` and these averages, `X - w = ∂λ + G(1)f - H(1)Q(1)G(1)f` with `f = ∂^*∂X`. -/
theorem LandauOperatorsConstants.HoldsAt.exists_sub_eq_of_isMinimal {K : LandauOperatorsConstants} {hG : G.LieInput} {S : SeqDom} {γ : ℝ} (hK : K.HoldsAt hG S RelativeAverage.oneC γ) {X w : Form1 N (SequenceAverages.N0 S)} (hX : ∀ μ x, X μ x ∈ G.lie) (hw : ∀ μ x, w μ x ∈ G.lie)
    (hXw : Qseq S (fun _ ↦ True) logM RelativeAverage.oneC X = Qseq S (fun _ ↦ True) logM RelativeAverage.oneC w)
    (hmin : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lie) → Qseq S (fun _ ↦ True) logM RelativeAverage.oneC A = Qseq S (fun _ ↦ True) logM RelativeAverage.oneC w → (curvEnergy (aC S) w).re ≤ (curvEnergy (aC S) A).re) :
    ∃ l : Form0 N (SequenceAverages.N0 S), (∀ x, l x ∈ G.lieC) ∧
      X - w = D0L (aC S) RelativeAverage.oneC l +
          (dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ (hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC X) -
            dirichletHpi hG Set.univ RelativeAverage.oneC 0 (Qseq S (fun _ ↦ True) logM RelativeAverage.oneC (dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ (hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC X)))) := by
  obtain ⟨F, hF⟩ : ∃ F, F = dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Qseq S (fun _ ↦ True) logM (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) := ⟨_, rfl⟩
  obtain ⟨l₁, hl₁, h₁⟩ := hK.exists_sub_dirichletHpi_oneC_eq fun μ x ↦ lie_subset_lieC (hX μ x)
  obtain ⟨l₂, hl₂, h₂⟩ := hK.exists_sub_dirichletHpi_oneC_eq fun μ x ↦ lie_subset_lieC (hw μ x)
  obtain ⟨hFlie, hHlie, hQ0, hsymm⟩ := hK.landauResponse_facts
  -- the source of the field of least energy is orthogonal to the fields without averages
  have hreal : ∀ d : Form1 N (SequenceAverages.N0 S), (∀ μ x, d μ x ∈ G.lie) → Q d = 0 → pairForm1 (aC S) w (hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC d) = 0 := fun d hd hd0 ↦ by
    have him : (pairForm1 (aC S) w (hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC d)).im = 0 := by
      rw [RetainedUnit.pair_hessLin_oneC]
      exact RetainedUnit.pair2_real_herm_im _ (RetainedUnit.D1_oneC_herm _ fun μ x ↦ (hw μ x).1) (RetainedUnit.D1_oneC_herm _ fun μ x ↦ (hd μ x).1)
    have hre : ∀ t : ℝ, 0 ≤ 2 * t * (pairForm1 (aC S) w (hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC d)).re + t ^ 2 * (curvEnergy (aC S) d).re := fun t ↦ by
      have h1 := hmin (w + (t : ℂ) • d) (fun μ x ↦ (G.lieSubmodule hG).add_mem (hw μ x) (G.smul_mem_lie (hd μ x) t)) (by rw [← hQ, map_add, map_smul, hd0, smul_zero, add_zero])
      rw [curvEnergy_add_smul hG (aC_ne S)] at h1
      have h2 : (2 * (t : ℂ) * pairForm1 (aC S) w (hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC d)).re = 2 * t * (pairForm1 (aC S) w (hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC d)).re := by
        rw [show (2 * (t : ℂ)) = ((2 * t : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
      have h3 : ((t : ℂ) ^ 2 * curvEnergy (aC S) d).re = t ^ 2 * (curvEnergy (aC S) d).re := by
        rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
      rw [Complex.add_re, Complex.add_re, h2, h3] at h1
      linarith only [h1]
    refine Complex.ext ?_ him
    generalize (pairForm1 (aC S) w (hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC d)).re = b at hre
    generalize (curvEnergy (aC S) d).re = e at hre
    -- `0 ≤ 2tb + t²e` for all `t`
    have h1 := hre (-b / (|e| + 1))
    have he : 0 < |e| + 1 := by positivity
    have h2 : 2 * (-b / (|e| + 1)) * b + (-b / (|e| + 1)) ^ 2 * e = b ^ 2 / (|e| + 1) ^ 2 * (e - 2 * (|e| + 1)) := by
      field_simp
      ring
    rw [h2] at h1
    have h3 : e - 2 * (|e| + 1) < 0 := by linarith only [le_abs_self e, abs_nonneg e]
    have h4 : b ^ 2 / (|e| + 1) ^ 2 ≤ 0 := by
      by_contra h
      exact absurd h1 (not_le.2 (mul_neg_of_pos_of_neg (not_le.1 h) h3))
    have h5 : b ^ 2 ≤ 0 := by
      have := (div_le_iff₀ (pow_pos he 2)).1 h4
      rwa [zero_mul] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg b))
  have hlieC : ∀ d : Form1 N (SequenceAverages.N0 S), (∀ μ x, d μ x ∈ G.lieC) → Q d = 0 → pairForm1 (aC S) d (hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC w) = 0 := fun d hd hd0 ↦ by
    obtain ⟨d₁, hd₁⟩ : ∃ d₁ : Form1 N (SequenceAverages.N0 S), d₁ = fun μ x ↦ (ℜ (d μ x) : Mat) := ⟨_, rfl⟩
    obtain ⟨d₂, hd₂⟩ : ∃ d₂ : Form1 N (SequenceAverages.N0 S), d₂ = fun μ x ↦ (ℑ (d μ x) : Mat) := ⟨_, rfl⟩
    have hl₁ : ∀ μ x, d₁ μ x ∈ G.lie := fun μ x ↦ hd₁ ▸ realPart_mem_lie (hd μ x)
    have hl₂ : ∀ μ x, d₂ μ x ∈ G.lie := fun μ x ↦ hd₂ ▸ imaginaryPart_mem_lie (hd μ x)
    have hdd : d = d₁ + Complex.I • d₂ := by
      rw [hd₁, hd₂]
      exact funext fun μ ↦ funext fun x ↦ (realPart_add_I_smul_imaginaryPart _).symm
    have hsum : ∀ c, Q d₁ c + Complex.I • Q d₂ c = 0 := fun c ↦ by
      have h1 := congrFun hd0 c
      rwa [hdd, map_add, map_smul] at h1
    have hh₁ : ∀ c, (Q d₁ c)ᴴ = Q d₁ c := fun c ↦ (hQ ▸ RetainedUnit.Qseq_oneC_mem_lie hG S hl₁ c : Q d₁ c ∈ G.lie).1
    have hh₂ : ∀ c, (Q d₂ c)ᴴ = Q d₂ c := fun c ↦ (hQ ▸ RetainedUnit.Qseq_oneC_mem_lie hG S hl₂ c : Q d₂ c ∈ G.lie).1
    have h₁ : Q d₁ = 0 := funext fun c ↦ by
      have h1 := congrArg Matrix.conjTranspose (hsum c)
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hh₁, hh₂, Matrix.conjTranspose_zero, Complex.star_def, Complex.conj_I, neg_smul] at h1
      have h2 : (2 : ℂ) • Q d₁ c = 0 := by
        rw [two_smul]
        calc Q d₁ c + Q d₁ c = (Q d₁ c + Complex.I • Q d₂ c) + (Q d₁ c + -(Complex.I • Q d₂ c)) := by abel
          _ = 0 := by rw [hsum, h1, add_zero]
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have h₂ : Q d₂ = 0 := funext fun c ↦ by
      have h1 := hsum c
      rw [h₁, Pi.zero_apply, zero_add] at h1
      exact (smul_eq_zero.1 h1).resolve_left Complex.I_ne_zero
    rw [hdd, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, pairForm1_hessLin_oneC_symm, pairForm1_hessLin_oneC_symm hG _ d₂, hreal d₁ hl₁ h₁, hreal d₂ hl₂ h₂, smul_zero, add_zero]
  have hzero : F (hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC w) - dirichletHpi hG Set.univ RelativeAverage.oneC 0 (Q (F (hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC w))) = 0 := by
    refine (pairForm1_nondegenerate (N := N) (a0_pos S)).1 _ fun A ↦ ?_
    rw [hF, hQ, hsymm, pairForm1_symm]
    exact hlieC _ (fun μ x ↦ (G.lieCSubmodule hG).sub_mem (hFlie A μ x) (hHlie _ μ x)) (hQ ▸ hQ0 A)
  refine ⟨l₁ - l₂, fun x ↦ (G.lieCSubmodule hG).sub_mem (hl₁ x) (hl₂ x), ?_⟩
  rw [← hF, ← hQ] at h₁ h₂ ⊢
  rw [hzero, add_zero] at h₂
  rw [← hQ] at hXw
  rw [hXw] at h₁
  rw [map_sub, ← h₂]
  calc X - w = (X - dirichletHpi hG Set.univ RelativeAverage.oneC 0 (Q w)) - (w - dirichletHpi hG Set.univ RelativeAverage.oneC 0 (Q w)) := by abel
    _ = _ := by rw [h₁]; abel

end CoreLean.WilsonLoop

end
