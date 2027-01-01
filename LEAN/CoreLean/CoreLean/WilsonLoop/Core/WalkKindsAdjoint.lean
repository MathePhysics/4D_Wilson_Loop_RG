module

public import CoreLean.KindSeminorm
public import CoreLean.KindsBlockNorm
public import CoreLean.MW4b1
public import CoreLean.SecondEntry22
public import CoreLean.StepUnitReal

/-!
# The adjoints of the fields and of the sources in divergence form

Core, `lem:real-walk-families`: the involution `f ↦ f^*` of the objects between which the walk families of `prop:parameter-field` act. The data on the layers have `WalkFamilies.dataConj`.

* `WalkFamilies.formConj`, `WalkFamilies.sourceConj`: the adjoints of the `1`-forms and of the sources in divergence form.
* `WalkFamilies.fSource_sourceConj`: **the current of the adjoint of a source, formed with `Ū`, is the adjoint of its current**.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal ConjAlgebra

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The norm of a vector of matrices is that of the vector of the adjoints. -/
theorem norm_pi_conjTranspose {ι : Type*} [Fintype ι] (f : ι → Mat) : ‖fun i ↦ (f i)ᴴ‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun i ↦ (Matrix.l2_opNorm_conjTranspose (f i)).le.trans (norm_le_pi_norm f i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ (Matrix.l2_opNorm_conjTranspose (f i)).ge.trans (norm_le_pi_norm (fun i ↦ (f i)ᴴ) i)

/-- The increments of the adjoint along a path, with the transports of `Ū`. -/
theorem norm_Ad_hol_conjCfg (U : Config N (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S))) (X Y : Mat) :
    ‖Ad ((conjCfg U).hol γ) Xᴴ - Yᴴ‖ = ‖Ad (U.hol γ) X - Y‖ := by
  rw [conjCfg_eq, hol_conjC, Ad_conjU, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]

theorem supSet_conjTranspose {ι : Type*} [Fintype ι] (F : ι → Fine → Mat) (X : Set Fine) : supSet (fun i x ↦ (F i x)ᴴ) X = supSet F X := by
  unfold supSet
  simp only [norm_pi_conjTranspose (N := N)]

theorem localHolder_conjCfg {ι : Type*} (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (F : ι → Fine → Mat) (y : WalkLocal.Bp S) :
    localHolder (conjCfg U) β (fun i x ↦ (F i x)ᴴ) y = localHolder U β F y := by
  unfold localHolder
  simp only [norm_Ad_hol_conjCfg]

variable {G : GaugeGroup N}

/-- **The adjoint of the `1`-forms**, with the forms with values in `𝔤^c`. -/
def formConj (hG : G.LieInput) (S : SeqDom) (β : ℝ) : (fieldKind1 (N := N) (S := S) β).ConjStr where
  star f μ x := (f μ x)ᴴ
  lieC :=
    { carrier := {f | ∀ μ x, f μ x ∈ G.lieC}
      add_mem' := fun hf hg μ x ↦ (G.lieCSubmodule hG).add_mem (hf μ x) (hg μ x)
      zero_mem' := fun _ _ ↦ (G.lieCSubmodule hG).zero_mem
      smul_mem' := fun a _ hf μ x ↦ (G.lieCSubmodule hG).smul_mem a (hf μ x) }
  star_star f := funext fun μ ↦ funext fun x ↦ Matrix.conjTranspose_conjTranspose _
  star_add f g := funext fun μ ↦ funext fun x ↦ Matrix.conjTranspose_add _ _
  star_smul a f := funext fun μ ↦ funext fun x ↦ by
    change (a • f μ x)ᴴ = starRingEnd ℂ a • (f μ x)ᴴ
    rw [Matrix.conjTranspose_smul]; rfl
  cont := continuous_pi fun μ ↦ continuous_pi fun x ↦ ((continuous_apply x).comp (continuous_apply μ)).matrix_conjTranspose
  blk_star U f y := by
    have hD (j : Fin 4 × Fin 4) (x : Site (SequenceAverages.N0 S)) : Dfw (a0 S : ℂ) (conjCfg U) j.2 (fun z ↦ (f j.1 z)ᴴ) x = (Dfw (a0 S : ℂ) U j.2 (f j.1) x)ᴴ :=
      Dfw_conjCfg (Complex.conj_ofReal _) U j.2 (f j.1) x
    simp only [fieldKind1, retainedBlockNorm]
    have h₁ (x : Site (SequenceAverages.N0 S)) : ‖fun i ↦ (f i x)ᴴ‖ = ‖fun i ↦ f i x‖ := norm_pi_conjTranspose fun i ↦ f i x
    have h₂ (x : Site (SequenceAverages.N0 S)) : ‖fun j : Fin 4 × Fin 4 ↦ Dfw (a0 S : ℂ) (conjCfg U) j.2 (fun z ↦ (f j.1 z)ᴴ) x‖ = ‖fun j : Fin 4 × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 (f j.1) x‖ := by
      rw [← norm_pi_conjTranspose fun j : Fin 4 × Fin 4 ↦ Dfw (a0 S : ℂ) U j.2 (f j.1) x]
      exact congrArg norm (funext fun j ↦ hD j x)
    have h₃ (j : Fin 4 × Fin 4) (x x' : Site (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S))) :
        ‖Ad ((conjCfg U).hol γ) (Dfw (a0 S : ℂ) (conjCfg U) j.2 (fun z ↦ (f j.1 z)ᴴ) x') - Dfw (a0 S : ℂ) (conjCfg U) j.2 (fun z ↦ (f j.1 z)ᴴ) x‖ =
          ‖Ad (U.hol γ) (Dfw (a0 S : ℂ) U j.2 (f j.1) x') - Dfw (a0 S : ℂ) U j.2 (f j.1) x‖ := by
      rw [hD, hD]
      exact norm_Ad_hol_conjCfg U γ _ _
    simp only [h₁, h₂, h₃]
  rest_star X f := funext fun μ ↦ funext fun x ↦ by
    simp only [fieldKind1]
    split_ifs
    · rfl
    · exact (Matrix.conjTranspose_zero).symm
  act_star u f := funext fun μ ↦ funext fun x ↦ by
    simp only [fieldKind1]
    exact Ad_conjU _ _
  lieC_star f hf μ x := CoreLean.GaugeGroup.conjTranspose_mem_lieC (hf μ x)

/-- **The adjoint of the sources in divergence form**, with the sources with values in `𝔤^c`. -/
def sourceConj (hG : G.LieInput) (S : SeqDom) (β : ℝ) : (divKind (N := N) (S := S) β).ConjStr where
  star s := (fun μ ν x ↦ (s.1 μ ν x)ᴴ, fun x ↦ (s.2.1 x)ᴴ, fun μ x ↦ (s.2.2 μ x)ᴴ)
  lieC :=
    { carrier := {s | (∀ μ ν x, s.1 μ ν x ∈ G.lieC) ∧ (∀ x, s.2.1 x ∈ G.lieC) ∧ ∀ μ x, s.2.2 μ x ∈ G.lieC}
      add_mem' := fun hf hg ↦ ⟨fun μ ν x ↦ (G.lieCSubmodule hG).add_mem (hf.1 μ ν x) (hg.1 μ ν x),
        fun x ↦ (G.lieCSubmodule hG).add_mem (hf.2.1 x) (hg.2.1 x), fun μ x ↦ (G.lieCSubmodule hG).add_mem (hf.2.2 μ x) (hg.2.2 μ x)⟩
      zero_mem' := ⟨fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem, fun _ ↦ (G.lieCSubmodule hG).zero_mem, fun _ _ ↦ (G.lieCSubmodule hG).zero_mem⟩
      smul_mem' := fun a _ hf ↦ ⟨fun μ ν x ↦ (G.lieCSubmodule hG).smul_mem a (hf.1 μ ν x),
        fun x ↦ (G.lieCSubmodule hG).smul_mem a (hf.2.1 x), fun μ x ↦ (G.lieCSubmodule hG).smul_mem a (hf.2.2 μ x)⟩ }
  star_star s := by simp only [Matrix.conjTranspose_conjTranspose]
  star_add s t := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.conjTranspose_add]
    rfl
  star_smul a s := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.conjTranspose_smul]
    rfl
  cont := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact continuous_pi fun μ ↦ continuous_pi fun ν ↦ continuous_pi fun x ↦ ((continuous_apply x).comp ((continuous_apply ν).comp ((continuous_apply μ).comp continuous_fst))).matrix_conjTranspose
    · exact continuous_pi fun x ↦ ((continuous_apply x).comp (continuous_fst.comp continuous_snd)).matrix_conjTranspose
    · exact continuous_pi fun μ ↦ continuous_pi fun x ↦ ((continuous_apply x).comp ((continuous_apply μ).comp (continuous_snd.comp continuous_snd))).matrix_conjTranspose
  blk_star U s y := by
    simp only [divKind]
    rw [supSet_conjTranspose s.2.2, supSet_conjTranspose (fun i : Fin 4 × Fin 4 ↦ s.1 i.1 i.2), supSet_conjTranspose (fun _ : Unit ↦ s.2.1),
      localHolder_conjCfg U β (fun i : Fin 4 × Fin 4 ↦ s.1 i.1 i.2) y, localHolder_conjCfg U β (fun _ : Unit ↦ s.2.1) y]
  rest_star X s := by
    simp only [divKind, apply_ite Matrix.conjTranspose, Matrix.conjTranspose_zero]
  act_star u s := by
    have h (x : Site (SequenceAverages.N0 S)) (A : Mat) : Ad (conjGauge u x) Aᴴ = (Ad (u x) A)ᴴ := Ad_conjU (u x) A
    simp only [divKind, h]
  lieC_star s hs := ⟨fun μ ν x ↦ CoreLean.GaugeGroup.conjTranspose_mem_lieC (hs.1 μ ν x), fun x ↦ CoreLean.GaugeGroup.conjTranspose_mem_lieC (hs.2.1 x),
    fun μ x ↦ CoreLean.GaugeGroup.conjTranspose_mem_lieC (hs.2.2 μ x)⟩

/-- **The current of the adjoint of a source** in divergence form, formed with `Ū`, is the adjoint of its current (Core, `lem:real-walk-families`, for the families whose terms depend on a source through its current): `f_{𝔰^*}(Ū) = f_𝔰(U)^*`. -/
theorem fSource_sourceConj [NeZero N] (hG : G.LieInput) (β : ℝ) (U : Config N (SequenceAverages.N0 S))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    fSource (conjCfg U) ((sourceConj hG S β).star s) = (formConj hG S β).star (fSource U s) := by
  have h := fSource_second (⟨U, s.1, s.2.1, s.2.2⟩ : Quad S N)
  have h' := fSource_second (⟨U, s.1, s.2.1, s.2.2⟩ : Quad S N).conj
  funext μ x
  exact (congrFun (congrFun h' μ) x).trans ((Quad.J_conj (⟨U, s.1, s.2.1, s.2.2⟩ : Quad S N) μ x).trans (congrArg Matrix.conjTranspose (congrFun (congrFun h μ) x).symm))

end CoreLean.WalkFamilies

end
