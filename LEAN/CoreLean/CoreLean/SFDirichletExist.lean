/-
`thm:small-field`(i) for a Dirichlet domain `Ω_D`: the compressed kernels of `Δ'_𝖺` on `Ω_D`, of `Q'G'²Q'^*` on `𝐁_D`
(`PsD_eq`), and of `Δ_{𝖺,D}` are invertible, and `G'`, `(Q'G'²Q'^*)^{-1}`, `G_D` are symmetric.

* `Gp_exists_dir`, `DeltaAD_ckern_eq`, `Gs_exists_dir`, `Gs_symm_of_dir`.
-/
module

public import CoreLean.SFDirichletSymm
public import CoreLean.SFExistence

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SFLocal SequenceOperators
  CompressedInverse SequenceIndex

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

/-- **The existence of `G'` with the domain `Ω_D`**: the compressed kernel of `Δ'_𝖺` on the `0`-forms of `Ω_D` with values
in `𝔤^c` is invertible when that of `Δ_S` on `Ω_D` is and `π` commutes with `Δ_S`. -/
theorem Gp_exists_dir [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF) (ΩD : Set (Site NF))
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq U (Wf S U)))) :
    IsUnit (ckern (piF0 hG ΩD) (DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1)) := by
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  rw [DeltaP_eq S U]
  set π := piF0 hG (Set.univ : Set (Site NF))
  have hπ : ∀ f, π (π f) = π f := fun f => piF0_idem hG _ f
  have hp0 : piProj hG (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simpa using proj_smul hG 0 (0 : Matrix (Fin N) (Fin N) ℂ)
  have hπP : ∀ f, π (piD ΩD f) = piD ΩD (π f) := fun f => by
    funext x
    by_cases hx : x ∈ ΩD <;> simp [π, piF0, piD_apply, Set.indicator_apply, hx, hp0]
  have h1 := ckern_mulproj_isUnit π (piD ΩD) (DeltaS S.toDomSeq U (Wf S U)) hπ hπP hcomm hK
  have hπD : π * piD ΩD = piF0 hG ΩD := LinearMap.ext fun f => by
    funext x
    by_cases hx : x ∈ ΩD <;> simp [π, piF0, piD_apply, Set.indicator_apply, hx, hp0]
  rw [hπD] at h1
  exact ckern_smul_isUnit (piF0 hG ΩD) _ (piF0_idem hG ΩD) (inv_ne_zero (pow_ne_zero 2 ha)) h1
/-- The compressed kernel of `Δ_{𝖺,D}` is that of `a₀^{-2}T_D(𝐔)` (the identity `hkey` of `GsD_eq`). -/
theorem DeltaAD_ckern_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ)
    (ΩD : Set (Site NF)) (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z))
    (hK : IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)))))
    (hT : Function.Bijective (kerLin (kerT S (Subtype.val : BD S ΩD → Site NF) X (Wf S (cfgX X)) ΩD)))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    ckern (piF1 hG ΩD) (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha) =
      ckern (piF1 hG ΩD) (((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)) := by
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have hU : ∀ μ x Z, piProj hG (Ad (cfgX X μ x) Z) = Ad (cfgX X μ x) (piProj hG Z) := fun μ x Z =>
    proj_Ad hG (hUc μ x) Z
  have hPs := (PsD_eq S hG X ΩD hU hW hK hT).2
  set π₁ := piF1 hG ΩD
  set PD := Pop S X (Wf S (cfgX X)) ΩD
  have hRs : ∀ f, RsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD f =
      piF0 hG ΩD f - piF0 hG Set.univ (PD f) := fun f => by
    show piF0 hG ΩD f - PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD f = _
    rw [hPs]; rfl
  have hkey : ∀ A, π₁ (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha
      (π₁ A)) = π₁ ((a ^ 2)⁻¹ • TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X) (π₁ A)) := fun A => by
    set B := π₁ A
    set f := Ds1L 1 (cfgX X) B
    have hD : DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha B =
        hessLin a hG ha (cfgX X) B + D0L a (cfgX X) (RsD S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD (Ds1L a (cfgX X) B)) +
        SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)
          ((1 : ℝ) : ℂ) B := rfl
    have hTU : TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X) B =
        hessLin 1 hG (one_ne_zero : (1 : ℂ) ≠ 0) (cfgX X) B + D0L 1 (cfgX X) ((1 - PD) f) +
          QOpc S X B := rfl
    rw [hD, hTU, hessLin_scale hG ha (one_ne_zero : (1 : ℂ) ≠ 0), D0L_scale, Ds1L_scale]
    simp only [LinearMap.smul_apply, map_smul, map_add, smul_add]
    have hP1 : π₁ (D0L 1 (cfgX X) (RsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (cfgX X) 1 ΩD f)) = π₁ (D0L 1 (cfgX X) ((1 - PD) f)) := by
      rw [hRs, map_sub, map_sub, piF1_D0L_mask S hG (cfgX X) hUc le_rfl,
        piF1_D0L_mask S hG (cfgX X) hUc (Set.subset_univ _), LinearMap.sub_apply, Module.End.one_apply, map_sub,
        map_sub]
    rw [hP1]
    simp only [QOpc, LinearMap.smul_apply, map_smul, smul_smul]
    congr 1
    · congr 1
      rw [← pow_two, inv_pow]
    · have ha2 : (a ^ 2)⁻¹ * (a ^ 2 * (((1 : ℝ) : ℂ))⁻¹) = 1 := by field_simp; simp
      rw [ha2, one_smul]
  refine LinearMap.ext fun x => ?_
  simp only [ckern_apply]
  rw [hkey]; rfl

/-- **The existence of `G_D`**: the compressed kernel of `Δ_{𝖺,D}` is invertible when that of `T_D(𝐔)` is. -/
theorem Gs_exists_dir [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ)
    (ΩD : Set (Site NF)) (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z))
    (hK : IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)))))
    (hT : Function.Bijective (kerLin (kerT S (Subtype.val : BD S ΩD → Site NF) X (Wf S (cfgX X)) ΩD)))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hU : IsUnit (ckern (piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))) :
    IsUnit (ckern (piF1 hG ΩD)
      (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha)) := by
  rw [DeltaAD_ckern_eq S hG X ΩD hUc hW hK hT ha]
  exact ckern_smul_isUnit _ _ (fun x => piF1_idem hG _ x) (inv_ne_zero (pow_ne_zero 2 ha)) hU

/-- **`G_D` is symmetric** for the pairing of `1`-forms at the concrete operator. -/
theorem Gs_symm_of_dir [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ) (ΩD : Set (Site NF))
    (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z))
    (hK : IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)))))
    (hT : Function.Bijective (kerLin (kerT S (Subtype.val : BD S ΩD → Site NF) X (Wf S (cfgX X)) ΩD)))
    (hU : IsUnit (ckern (piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (A B : Form1 N NF) :
    pairForm1 (PairConcrete.aC S)
        (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
          (PairConcrete.aC_ne S) A) B =
      pairForm1 (PairConcrete.aC S) A
        (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD
          (PairConcrete.aC_ne S) B) := by
  let d : PairConcrete.Data S N := ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), cfgX X, 0, 1, ΩD⟩
  have hU' : ∀ μ x Z, piProj hG (Ad (cfgX X μ x) Z) = Ad (cfgX X μ x) (piProj hG Z) := fun μ x Z =>
    proj_Ad hG (hUc μ x) Z
  have hcomm := DeltaS_comm_pi S hG (cfgX X) (Wf S (cfgX X)) hU' hW
  have hK0 : SequenceSymmetry.UnitG' S hG d := Gp_exists_dir S hG (cfgX X) ΩD hcomm hK
  have hKM : UnitMD S hG d := (PsD_eq S hG X ΩD hU' hW hK hT).1
  have hKG := Gs_exists_dir S hG X ΩD hUc hW hK hT (PairConcrete.aC_ne S) hU
  exact GsD_symm S hG d hK0 hKM hKG A B

end SFBounds
end CoreLean

end
