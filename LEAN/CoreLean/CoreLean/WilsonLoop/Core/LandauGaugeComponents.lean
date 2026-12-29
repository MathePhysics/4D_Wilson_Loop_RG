module

public import CoreLean.LevelsBridge
public import CoreLean.RetainedLandauGaugeStatement
public import CoreLean.SFDirichletOps
public import CoreLean.WilsonLoop.ForMathlib.Algebra.GroupWithZero.RingInverse
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexify

/-!
# The operators of the Landau gauge at the trivial configuration act on the components alike

At the trivial configuration `U = 1` the operators of Core `def:operators` do not transport: the
differences `D(1)`, `D^*(1)` (`SequenceOperators.D0L`, `Ds1L`), the averages `Q'(1)` of the
`0`-forms (`Qpseq`) and their transpose `Q'(1)^*` (`QpseqStar`) act on a form with values in
`M_N(ℂ)` alike on every component: they commute with every complex linear map `Φ` of `M_N(ℂ)`
applied to the values.  The compressions `π_{F_0}` (`piF0`, `piB`) are the projection `π` onto
`𝔤^c` on the values, and commute with the maps `Φ` which commute with `π`; so do the compressed
inverses (`CompressedInverse.cinv`) and the operators `G'`, `P`, `R = π_{F_0} - P` built from them
(`CompressedInverse.commute_cinv`, `commute_Xop`, `commute_Rop`), whatever the Dirichlet domain and
whether or not the inverses exist.  Hence the linearised Landau gauge `R(1) D^*(1) A = 0`
(`RetainedGauge.InLandauGauge` at `U₀ = 1`) is preserved by these maps
(`RetainedGauge.InLandauGauge.oneC_comp`), in particular by the complexification of every real
linear map `φ` of `𝔤` (`LieSpace.complexify`): a form `A` with values in `𝔤` in the Landau gauge
of `1` stays there when `φ` is applied to its values (`RetainedGauge.InLandauGauge.oneC_comp_lie`).

This is the step "every operator of the Landau gauge is `A ⊗ id_𝔤` at the trivial configuration"
of Supplement `S-lem:level-lift`(ii), with no simplicity of `G`.

## Main definitions

* `RetainedGauge.landauGaugeSubmodule`: the Landau gauge, a subspace of the `1`-forms
  (`InLandauGauge.add`, `InLandauGauge.sub`, `InLandauGauge.smul`, `InLandauGauge.smul_iff`).

## Main statements

* `CompressedInverse.commute_cinv`, `CompressedInverse.commute_Xop`,
  `CompressedInverse.commute_Rop`: the compressed inverse, `P` and `R` commute with the maps which
  commute with, or intertwine, their ingredients.
* `SequenceOperators.D0L_oneC_comp`, `Ds1L_oneC_comp`, `Qpseq_oneC_comp`, `QpseqStar_oneC_comp`,
  `DeltaP_oneC_comp`: the operators at `1` commute with every complex linear map of the values;
  `QpseqStar` through the transpose `traceTranspose Φ` of `Φ` for the trace form `tr XY`
  (`traceMulForm_nondegenerate`, `wpair_comp_left`).
* `SequenceOperators.piF0_comp`, `SFBounds.piB_comp`, `SequenceOperators.Gp_oneC_comp`: the
  compressions and `G'(1)` commute with the maps of the values which commute with `π`.
* `SFBounds.RsD_oneC_comp`: `R(1)` commutes with the maps of the values which commute with `π`.
* `RetainedGauge.InLandauGauge.oneC_comp`, `RetainedGauge.InLandauGauge.oneC_comp_lie`: the
  Landau gauge at `1` is preserved by these maps.

## References

* Core `def:operators`, `def:dirichlet-domain`(i), `thm:background-field`(ii).
* Supplement `S-lem:level-lift`(ii).
-/

@[expose] public section

open Matrix

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The compressed inverses commute with what commutes with their ingredients -/

namespace CompressedInverse

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- `ΠTΠ + 1 - Π` commutes with what commutes with `Π` and `T`. -/
theorem commute_ckern {Φ P T : Module.End ℂ V} (hP : Commute Φ P) (hT : Commute Φ T) :
    Commute Φ (ckern P T) :=
  ((hP.mul_right hT).mul_right hP).add_right ((Commute.one_right Φ).sub_right hP)

/-- **The compressed inverse commutes with what commutes with `Π` and `T`**, whether or not
`ΠTΠ + 1 - Π` is invertible (`Commute.ringInverse_right`). -/
theorem commute_cinv {Φ P T : Module.End ℂ V} (hP : Commute Φ P) (hT : Commute Φ T) :
    Commute Φ (cinv P T) :=
  hP.mul_right (commute_ckern hP hT).ringInverse_right

variable {ΦV : Module.End ℂ V} {ΦW : Module.End ℂ W} {PB : Module.End ℂ W}
  {P0 Gp : Module.End ℂ V} {Q : V →ₗ[ℂ] W} {Qs : W →ₗ[ℂ] V}

/-- `Q'G'^2Q'^*` commutes with the maps which `Q'`, `Q'^*` intertwine and which commute with
`G'`. -/
theorem commute_Mop (hGp : Commute ΦV Gp) (hQ : ∀ x, ΦW (Q x) = Q (ΦV x))
    (hQs : ∀ y, ΦV (Qs y) = Qs (ΦW y)) : Commute ΦW (Mop Gp Q Qs) := by
  have hG : ∀ x, ΦV (Gp x) = Gp (ΦV x) := fun x ↦ LinearMap.congr_fun hGp.eq x
  refine LinearMap.ext fun y ↦ ?_
  simp only [mul_apply_eq_comp, Mop, LinearMap.comp_apply, hQ, hG, hQs]

/-- **`P = G'Q'^*(Q'G'^2Q'^*)^{-1}Q'G'` commutes with the maps which `Q'`, `Q'^*` intertwine and
which commute with `G'` and `Π_B`.** -/
theorem commute_Xop (hPB : Commute ΦW PB) (hGp : Commute ΦV Gp) (hQ : ∀ x, ΦW (Q x) = Q (ΦV x))
    (hQs : ∀ y, ΦV (Qs y) = Qs (ΦW y)) : Commute ΦV (Xop PB Gp Q Qs) := by
  have hG : ∀ x, ΦV (Gp x) = Gp (ΦV x) := fun x ↦ LinearMap.congr_fun hGp.eq x
  have hC : ∀ y, ΦW (cinv PB (Mop Gp Q Qs) y) = cinv PB (Mop Gp Q Qs) (ΦW y) := fun y ↦
    LinearMap.congr_fun (commute_cinv hPB (commute_Mop hGp hQ hQs)).eq y
  refine LinearMap.ext fun x ↦ ?_
  simp only [mul_apply_eq_comp, Xop_apply, hG, hQs, hC, hQ]

/-- **`R = Π_0 - P` commutes with the maps which `Q'`, `Q'^*` intertwine and which commute with
`Π_0`, `G'` and `Π_B`.** -/
theorem commute_Rop (hP0 : Commute ΦV P0) (hPB : Commute ΦW PB) (hGp : Commute ΦV Gp)
    (hQ : ∀ x, ΦW (Q x) = Q (ΦV x)) (hQs : ∀ y, ΦV (Qs y) = Qs (ΦW y)) :
    Commute ΦV (Rop P0 PB Gp Q Qs) :=
  hP0.sub_right (commute_Xop hPB hGp hQ hQs)

end CompressedInverse

/-! ### The operators at the trivial configuration commute with the maps of the values -/

namespace SequenceOperators

open Lattices SequenceIndex SequenceAverages ConcretePairing RelativeAverage MultiscaleAverages

variable (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)

variable {n : ℕ} (a : ℂ)

/-- **`D(1)` acts on the values alike**: `D(1)(Φ ∘ λ) = Φ ∘ D(1)λ`. -/
theorem D0L_oneC_comp (l : Form0 N n) :
    D0L a oneC (fun x ↦ Φ (l x)) = fun μ x ↦ Φ (D0L a oneC l μ x) := by
  funext μ x
  simp [D0L, D0, Dfw, oneC, map_smul, map_sub]

/-- **`D^*(1)` acts on the values alike**: `D^*(1)(Φ ∘ A) = Φ ∘ D^*(1)A`. -/
theorem Ds1L_oneC_comp (A : Form1 N n) :
    Ds1L a oneC (fun μ x ↦ Φ (A μ x)) = fun x ↦ Φ (Ds1L a oneC A x) := by
  funext x
  simp [Ds1L, Ds1, Dbw, Config.val, oneC, map_sum, map_smul, map_sub]

/-- **The composite block averages `Q'_j(1)` act on the values alike.** -/
theorem Qpcomp_oneC_comp (h m k : ℕ) :
    ∀ (j : ℕ) (l : Form0 N (nn h m k 0)),
      Qpcomp h m k (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC j (fun x ↦ Φ (l x)) =
        fun y ↦ Φ (Qpcomp h m k (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC j l y)
  | 0, _ => rfl
  | j + 1, l => by
    rw [Qpcomp_succ, LinearMap.comp_apply, Qpcomp_oneC_comp h m k j l, LevelsBridge.mpow_oneC]
    funext y
    simp [QpStep_apply, blockAvg, trans_oneC, map_sum, map_smul]

variable (S : SeqDom)

/-- **`Q'(1)` acts on the values alike**: `Q'(1)(Φ ∘ λ) = Φ ∘ Q'(1)λ`. -/
theorem Qpseq_oneC_comp (l : Form0 N (SequenceAverages.N0 S)) :
    Qpseq S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC (fun x ↦ Φ (l x)) =
      fun y ↦ Φ (Qpseq S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC l y) := by
  funext y
  rw [Qpseq_apply, Qpcomp_oneC_comp, Qpseq_apply]

/-! #### The transposes -/

/-- **The trace form `tr XY` of `M_N(ℂ)` is nondegenerate** (`wpair_nondegenerate` on one
point). -/
theorem traceMulForm_nondegenerate : (traceMulForm (N := N)).Nondegenerate := by
  have h := wpair_nondegenerate (N := N) (fun _ : Unit ↦ (1 : ℝ)) fun _ ↦ one_pos
  have hsep : LinearMap.SeparatingLeft (traceMulForm (N := N)) := fun X hX ↦
    congrFun (h.1 (fun _ ↦ X) fun g ↦ by simp [← traceMulForm_apply, hX]) ()
  refine ⟨hsep, fun Y hY ↦ hsep Y fun X ↦ ?_⟩
  rw [traceMulForm_comm]
  exact hY X

/-- **The transpose of a linear map of `M_N(ℂ)` for the trace form**: `tr Φᵀ(X) Y = tr X Φ(Y)`
(`ntr_traceTranspose_mul`). -/
def traceTranspose : Mat →ₗ[ℂ] Mat :=
  transpose traceMulForm traceMulForm traceMulForm_nondegenerate Φ

theorem ntr_traceTranspose_mul (X Y : Mat) : ntr (traceTranspose Φ X * Y) = ntr (X * Φ Y) := by
  simpa [traceTranspose] using
    transpose_spec traceMulForm traceMulForm traceMulForm_nondegenerate Φ X Y

/-- `tr Φ(X) Y = tr X Φᵀ(Y)`, the trace being cyclic. -/
theorem ntr_mul_traceTranspose (X Y : Mat) : ntr (Φ X * Y) = ntr (X * traceTranspose Φ Y) := by
  rw [← traceMulForm_apply, traceMulForm_comm, traceMulForm_apply, ← ntr_traceTranspose_mul,
    ← traceMulForm_apply, traceMulForm_comm, traceMulForm_apply]

/-- **A map of the values moves across the weighted pairing as its transpose**:
`(Φ ∘ f, g)_w = (f, Φᵀ ∘ g)_w`. -/
theorem wpair_comp_left {ι : Type*} [Fintype ι] (w : ι → ℂ) (f g : ι → Mat) :
    wpair w (fun i ↦ Φ (f i)) g = wpair w f (fun i ↦ traceTranspose Φ (g i)) := by
  simp only [wpair_apply, ntr_mul_traceTranspose]

/-- **`Q'(1)^*` acts on the values alike**: `Q'(1)^*(Φ ∘ μ) = Φ ∘ Q'(1)^*μ`.  Moving `Φ` across
the pairings as `Φᵀ` (`wpair_comp_left`), this is `Q'(1)Φᵀ = Φᵀ Q'(1)` (`Qpseq_oneC_comp`). -/
theorem QpseqStar_oneC_comp (μ : BPt S → Mat) :
    QpseqStar S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC (fun y ↦ Φ (μ y)) =
      fun x ↦ Φ (QpseqStar S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC μ x) := by
  refine sub_eq_zero.1 ((pairForm0_nondegenerate (N := N) (a0_pos S)).1 _ fun l ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  calc pairForm0 ((a0 S : ℝ) : ℂ)
        (QpseqStar S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC fun y ↦ Φ (μ y)) l
      = pairB S N (fun y ↦ Φ (μ y))
          (Qpseq S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC l) := QpseqStar_spec ..
    _ = pairB S N μ
          (Qpseq S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC
            fun x ↦ traceTranspose Φ (l x)) := by
        rw [Qpseq_oneC_comp]
        exact wpair_comp_left Φ _ _ _
    _ = pairForm0 ((a0 S : ℝ) : ℂ)
          (QpseqStar S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC μ)
          (fun x ↦ traceTranspose Φ (l x)) := (QpseqStar_spec ..).symm
    _ = pairForm0 ((a0 S : ℝ) : ℂ)
          (fun x ↦ Φ (QpseqStar S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC μ x)) l :=
        (wpair_comp_left Φ _ _ _).symm

/-! #### The operators built from them -/

/-- The multiplication by weights acts on the values alike. -/
theorem mulW_comp {ι : Type*} (v : ι → ℂ) (μ : ι → Mat) :
    mulW v (fun i ↦ Φ (μ i)) = fun i ↦ Φ (mulW v μ i) := by
  funext i
  simp [mulW]

/-- **`Q'(1)^*𝖺Q'(1)` acts on the values alike.** -/
theorem constraintOp0_oneC_comp (aa : ℝ) (l : Form0 N (SequenceAverages.N0 S)) :
    constraintOp0 S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC aa (fun x ↦ Φ (l x)) =
      fun x ↦ Φ (constraintOp0 S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC aa l x) := by
  simp only [constraintOp0, LinearMap.comp_apply, Qpseq_oneC_comp, mulW_comp, QpseqStar_oneC_comp]

/-- **`Δ'_𝖺(1) = D^*(1)D(1) + Q'(1)^*𝖺Q'(1)` acts on the values alike.** -/
theorem DeltaP_oneC_comp (aa : ℝ) (l : Form0 N (SequenceAverages.N0 S)) :
    DeltaP S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC aa (fun x ↦ Φ (l x)) =
      fun x ↦ Φ (DeltaP S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC aa l x) := by
  funext x
  simp only [DeltaP, LinearMap.add_apply, LinearMap.comp_apply, D0L_oneC_comp, Ds1L_oneC_comp,
    constraintOp0_oneC_comp, Pi.add_apply, map_add]

variable {G : GaugeGroup N} (hG : G.LieInput) {Φ}

/-- **The compression `π_{F_0}` commutes with the maps of the values which commute with `π`.** -/
theorem piF0_comp (hΦ : ∀ X, Φ (piProj hG X) = piProj hG (Φ X)) (ΩD : Set (Site n))
    (l : Form0 N n) : piF0 hG ΩD (fun x ↦ Φ (l x)) = fun x ↦ Φ (piF0 hG ΩD l x) := by
  funext x
  by_cases hx : x ∈ ΩD <;> simp [piF0, hx, hΦ]

/-- **`G'(1)` commutes with the maps of the values which commute with `π`**, whatever the
Dirichlet domain (`CompressedInverse.commute_cinv`). -/
theorem Gp_oneC_comp [NeZero N] (hΦ : ∀ X, Φ (piProj hG X) = piProj hG (Φ X)) (aa : ℝ)
    (ΩD : Set (Site (SequenceAverages.N0 S))) (l : Form0 N (SequenceAverages.N0 S)) :
    Gp S hG (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC aa ΩD (fun x ↦ Φ (l x)) =
      fun x ↦ Φ (Gp S hG (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC aa ΩD l x) := by
  have h := CompressedInverse.commute_cinv (Φ := Φ.compLeft (Site (SequenceAverages.N0 S)))
    (P := piF0 hG ΩD) (T := DeltaP S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC aa)
    (LinearMap.ext fun l ↦ (piF0_comp hG hΦ ΩD l).symm)
    (LinearMap.ext fun l ↦ (DeltaP_oneC_comp Φ S aa l).symm)
  exact (LinearMap.congr_fun h l).symm

end SequenceOperators

namespace SFBounds

open Lattices SequenceIndex SequenceAverages SequenceOperators RelativeAverage

variable {G : GaugeGroup N} (hG : G.LieInput) {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ]
  Matrix (Fin N) (Fin N) ℂ} (S : SeqDom)

/-- The compression `π_B` of the functions on `𝐁` commutes with the maps of the values which
commute with `π`. -/
theorem piB_comp [NeZero N] (hΦ : ∀ X, Φ (piProj hG X) = piProj hG (Φ X))
    (ΩD : Set (Site (SequenceAverages.N0 S))) (μ : BPt S → Mat) :
    piB S hG ΩD (fun y ↦ Φ (μ y)) = fun y ↦ Φ (piB S hG ΩD μ y) := by
  funext y
  by_cases hy : ptOfBP S y ∈ BD S ΩD <;> simp [piB, hy, hΦ]

/-- **`R(1)` commutes with the maps of the values which commute with `π`**, whatever the
Dirichlet domain and whether or not the inverses of `Δ'_𝖺` and of `Q'G'^2Q'^*` exist
(`CompressedInverse.commute_Rop`): `R(1)(Φ ∘ λ) = Φ ∘ R(1)λ`. -/
theorem RsD_oneC_comp [NeZero N] (hΦ : ∀ X, Φ (piProj hG X) = piProj hG (Φ X)) (aa : ℝ)
    (ΩD : Set (Site (SequenceAverages.N0 S))) (l : Form0 N (SequenceAverages.N0 S)) :
    RsD S hG (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC aa ΩD (fun x ↦ Φ (l x)) =
      fun x ↦ Φ (RsD S hG (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC aa ΩD l x) := by
  have h := CompressedInverse.commute_Rop (ΦV := Φ.compLeft (Site (SequenceAverages.N0 S)))
    (ΦW := Φ.compLeft (BPt S)) (P0 := piF0 hG ΩD) (PB := piB S hG ΩD)
    (Gp := Gp S hG (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC aa ΩD)
    (Q := Qpseq S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC)
    (Qs := QpseqStar S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) oneC)
    (LinearMap.ext fun l ↦ (piF0_comp hG hΦ ΩD l).symm)
    (LinearMap.ext fun μ ↦ (piB_comp hG S hΦ ΩD μ).symm)
    (LinearMap.ext fun l ↦ (Gp_oneC_comp S hG hΦ aa ΩD l).symm)
    (fun l ↦ (Qpseq_oneC_comp Φ S l).symm) (fun μ ↦ (QpseqStar_oneC_comp Φ S μ).symm)
  exact (LinearMap.congr_fun h l).symm

end SFBounds

/-! ### The Landau gauge at the trivial configuration -/

namespace RetainedGauge

open Lattices SequenceAverages SequenceOperators SFBounds RelativeAverage PairConcrete
  GaugeGroup

variable [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {ΩD : Set (Tor (ellT S.L S.mT))} {U₀ : Config N (SequenceAverages.N0 S)}
  {A B : Form1 N (SequenceAverages.N0 S)}

variable (S hG ΩD U₀) in
/-- **The Landau gauge as a subspace** (Core `thm:background-field`(ii)): the kernel of the
complex linear map `A ↦ R(U₀) D^*(U₀) A` of the `1`-forms, whose members are the forms in the
Landau gauge of `U₀` (`mem_landauGaugeSubmodule`). -/
def landauGaugeSubmodule : Submodule ℂ (Form1 N (SequenceAverages.N0 S)) :=
  LinearMap.ker (RsD S hG (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) U₀ 1 (S.ef ⁻¹' ΩD) ∘ₗ
    Ds1L (aC S) U₀)

@[simp]
theorem mem_landauGaugeSubmodule :
    A ∈ landauGaugeSubmodule S hG ΩD U₀ ↔ InLandauGauge S hG ΩD U₀ A :=
  Iff.rfl

theorem InLandauGauge.zero : InLandauGauge S hG ΩD U₀ 0 :=
  (landauGaugeSubmodule S hG ΩD U₀).zero_mem

/-- **The Landau gauge is a linear condition**: the sum of two forms in the gauge is in it. -/
theorem InLandauGauge.add (hA : InLandauGauge S hG ΩD U₀ A) (hB : InLandauGauge S hG ΩD U₀ B) :
    InLandauGauge S hG ΩD U₀ (A + B) :=
  (landauGaugeSubmodule S hG ΩD U₀).add_mem hA hB

/-- **The Landau gauge is a linear condition**: the difference of two forms in the gauge is in
it. -/
theorem InLandauGauge.sub (hA : InLandauGauge S hG ΩD U₀ A) (hB : InLandauGauge S hG ΩD U₀ B) :
    InLandauGauge S hG ΩD U₀ (A - B) :=
  (landauGaugeSubmodule S hG ΩD U₀).sub_mem hA hB

/-- **The Landau gauge is a linear condition**: a multiple of a form in the gauge is in it. -/
theorem InLandauGauge.smul (c : ℂ) (hA : InLandauGauge S hG ΩD U₀ A) :
    InLandauGauge S hG ΩD U₀ (c • A) :=
  (landauGaugeSubmodule S hG ΩD U₀).smul_mem c hA

/-- **The Landau gauge is homogeneous**: for `c ≠ 0`, `cA` is in the gauge if and only if `A`
is. -/
theorem InLandauGauge.smul_iff {c : ℂ} (hc : c ≠ 0) :
    InLandauGauge S hG ΩD U₀ (c • A) ↔ InLandauGauge S hG ΩD U₀ A :=
  (landauGaugeSubmodule S hG ΩD U₀).smul_mem_iff hc

/-- **The Landau gauge at `1` is preserved by the maps of the values which commute with `π`**
(Supplement `S-lem:level-lift`(ii): at the trivial configuration the operators of the Landau gauge
act on the components alike): if `R(1) D^*(1) A = 0`, then `R(1) D^*(1) (Φ ∘ A) = 0`
(`Ds1L_oneC_comp`, `SFBounds.RsD_oneC_comp`). -/
theorem InLandauGauge.oneC_comp {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : ∀ X, Φ (piProj hG X) = piProj hG (Φ X)) (hA : InLandauGauge S hG ΩD oneC A) :
    InLandauGauge S hG ΩD oneC (fun μ x ↦ Φ (A μ x)) := by
  rw [← mem_landauGaugeSubmodule, landauGaugeSubmodule, LinearMap.mem_ker,
    LinearMap.comp_apply] at *
  rw [Ds1L_oneC_comp, RsD_oneC_comp hG S hΦ, hA]
  funext x
  exact map_zero Φ

/-- **The Landau gauge at `1` is preserved by the real linear maps of `𝔤`**: if a form `A` with
values in `𝔤` is in the Landau gauge of `1`, so is `φ ∘ A` for every real linear map `φ` of `𝔤`
(`InLandauGauge.oneC_comp` with the complexification `LieSpace.complexify φ`, which commutes with
`π` and is `φ` on `𝔤`).  No simplicity of `G` is used. -/
theorem InLandauGauge.oneC_comp_lie (φ : LieSpace hG →ₗ[ℝ] LieSpace hG)
    (hAl : ∀ μ x, A μ x ∈ G.lie) (hA : InLandauGauge S hG ΩD oneC A) :
    InLandauGauge S hG ΩD oneC (fun μ x ↦ LieSpace.val (φ (LieSpace.proj hG (A μ x)))) := by
  have h := hA.oneC_comp (Φ := LieSpace.complexify φ) fun X ↦ by
    rw [LieSpace.complexify_piProj, LieSpace.piProj_complexify]
  convert h using 3 with μ x
  rw [LieSpace.proj_eq_mk (hAl μ x), ← LieSpace.complexify_val, LieSpace.val_mk]

end RetainedGauge

end CoreLean
