module

public import CoreLean.WilsonLoop.Core.LandauLiftMinimiser

/-!
# A field and the minimal field of its averages at the trivial configuration

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The fine field": let `X` be a field with values in `𝔤^c`, `H(1)` the minimiser and `G(1)` the Green operator of the trivial configuration (`thm:landau-operators`). Then `X - H(1)Q(1)X` is a gradient plus the response `G(1)f - H(1)Q(1)G(1)f` of the source `f = ∂^*∂X`. Indeed `X = G(1)Δ_𝖺X`, where `Δ_𝖺X = f + ∂R∂^*X + Q^*𝖺QX`;
the second term gives the gradient `∂G'R∂^*X`, whose averages vanish, and `H(1)Q(1)G(1)Q^* = G(1)Q^*`. So the difference decays from the set where the source is not zero, by the bounds of the kernels of the two operators, and no bound of `R` is needed.

* `Qseq_oneC_mem_lieC`: the averages of a field with values in `𝔤^c`.
* `LandauOperatorsConstants.HoldsAt.exists_sub_dirichletHpi_oneC_eq`: the identity.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator ComplexStarModule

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

/-- **A field and the minimal field of its averages** (Core, the proof of `lem:cell-energy`, "The fine field"): `X - H(1)Q(1)X = ∂λ + G(1)f - H(1)Q(1)G(1)f` with `f = ∂^*∂X`, for a field `X` with values in `𝔤^c`. -/
theorem LandauOperatorsConstants.HoldsAt.exists_sub_dirichletHpi_oneC_eq {K : LandauOperatorsConstants} {hG : G.LieInput} {S : SeqDom} {γ : ℝ} (hK : K.HoldsAt hG S RelativeAverage.oneC γ) {X : Form1 N (SequenceAverages.N0 S)} (hX : ∀ μ x, X μ x ∈ G.lieC) :
    ∃ l : Form0 N (SequenceAverages.N0 S), (∀ x, l x ∈ G.lieC) ∧
      X - dirichletHpi hG Set.univ RelativeAverage.oneC 0 (Qseq S (fun _ ↦ True) logM RelativeAverage.oneC X) =
        D0L (aC S) RelativeAverage.oneC l +
          (dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ (hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC X) -
            dirichletHpi hG Set.univ RelativeAverage.oneC 0 (Qseq S (fun _ ↦ True) logM RelativeAverage.oneC (dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ (hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC X)))) := by
  classical
  rw [LandauOperatorsConstants.HoldsAt, RelativeAverage.oneC_eq_one, current_one, ← RelativeAverage.oneC_eq_one] at hK
  simp only [RetainedLandauOperatorsAt, RetainedUnit.moveC_truncD_zero S Set.univ] at hK
  obtain ⟨⟨-, hT, -, hY, -⟩, -, -, hQH, hcl⟩ := hK
  obtain ⟨-, -, ⟨hFD, -, hQFD, -⟩, -, hsym⟩ := hcl (by rw [RelativeAverage.oneC_eq_one, current_one])
  have hFs := (hsym fun _ _ ↦ G.carrier.one_mem).1 _ (Set.mem_insert _ _)
  -- notation
  obtain ⟨F, hF⟩ : ∃ F, F = dirichletGpi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Qseq S (fun _ ↦ True) logM (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) := ⟨_, rfl⟩
  obtain ⟨Qs, hQs⟩ : ∃ Qs, Qs = QseqStar S (fun _ ↦ True) logM (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = retainedLayerInverseL hG Set.univ (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) F := ⟨_, rfl⟩
  have hH : ∀ ν, dirichletHpi hG Set.univ RelativeAverage.oneC 0 ν = F (Qs (I ν)) := fun ν ↦ by rw [hF, hQs, hI, hF]; rfl
  have hPX : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lieC) → piF1 hG (S.ef ⁻¹' Set.univ) A = A := fun A hA ↦ piF1_univ_lieC hG hA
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
  -- `H Q F Q^* = F Q^*`
  have hkey : ∀ μ, F (Qs (I (Q (F (Qs μ))))) = F (Qs μ) := fun μ ↦ by
    refine sub_eq_zero.1 ((pairForm1_nondegenerate (N := N) (a0_pos S)).1 _ fun A ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    calc pairForm1 (aC S) (F (Qs (I (Q (F (Qs μ)))))) A = pairLB S N (I (Q (F (Qs μ)))) (Q (F A)) := by rw [hFs', hQs']
      _ = pairLB S N (I (Q (F A))) (Q (F (Qs μ))) := by rw [hIs, pairLB_symm]
      _ = pairForm1 (aC S) (Qs μ) (F (Qs (I (Q (F A))))) := by rw [← hQs', ← hFs', pairForm1_symm]
      _ = pairLB S N μ (Q (F A)) := by rw [hQs', hMI]
      _ = pairForm1 (aC S) (F (Qs μ)) A := by rw [← hQs', ← hFs']
  -- the field as a response
  have hres : F ((DeltaAD S hG (fun _ ↦ True) logM RelativeAverage.oneC 1 (S.ef ⁻¹' Set.univ) (aC_ne S) - dirichletDeltaPi S hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, S.ef ⁻¹' Set.univ⟩) X) = X := by
    have h1 := CompressedInverse.cinv_T_P (piF1_idem hG _) hT X
    rw [hPX X hX] at h1
    rw [hF]
    exact h1
  rw [RetainedUnit.dirichletDeltaPi_zero hG S _ rfl, sub_zero] at hres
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

end CoreLean.WilsonLoop

end
