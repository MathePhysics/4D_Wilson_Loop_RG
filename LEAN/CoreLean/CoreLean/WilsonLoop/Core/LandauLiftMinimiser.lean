module

public import CoreLean.WilsonLoop.Core.CriticalPathLinear
public import CoreLean.WilsonLoop.Core.CurrentLinearPart
public import CoreLean.WilsonLoop.Core.FullSeqLayers
public import CoreLean.WilsonLoop.Core.LandauLift
public import CoreLean.WilsonLoop.Core.LayerRowsTranslation
public import CoreLean.WilsonLoop.Core.StepLandauOperators

/-!
# The derivative of the lift in the Landau gauge is the minimiser `H`

At the trivial configuration the background field of a field `B` of `T^{(n+1)}` is to first order
`H_{n+1}B`, the minimiser of `⟨∂A, ∂A⟩` in the Landau gauge under the constraint on the average
(Supplement `S-lem:top-taylor`(i), `S-lem:level-lift`(ii)). In Lean the first is the derivative at
`0` of the lift `B_0` (`ZeroCouplingSetting.landauLift`), and the second upstream's `dirichletHpi`
at `U = 1` and the current `0`, whose kernel `thm:landau-operators`(iii) bounds. This file
identifies the two.

## Main statements

* `DomainSeq.dirichletHpi_layerRows_levelAverage`: on a full sequence, a critical field in the
  Landau gauge of `1` is `H(1)` of the rows of its average.
* `ZeroCouplingSetting.eventually_dirichletHpi_layerRows_eq`: `H(1)ℓB = L^{n+1} DB_0(0)B`, `ℓB` the
  rows of `B` on the torus sequence.
* `LandauOperatorsConstants.HoldsAt.curvatureEnergy_dirichletHpi_oneC_lt`,
  `LandauOperatorsConstants.HoldsAt.minimiserKernelBounds_dirichletHpi_oneC`: the variational clause
  and the kernel bounds of `H(1)`.

## References

* Core `def:landau-operators`(iv), `thm:landau-operators`(iii), (iv), `eq:minimiser-kernel`;
  Supplement `S-lem:top-taylor`(i), `S-lem:level-lift`(ii).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex WalkLocal BlockFormDirichlet GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The energy `½⟨A, Δ(1)A⟩` of the variational clause at `U = 1` is `½a²⟨∂A, ∂A⟩`. -/
private theorem half_re_pairForm1_hessLin_oneC (hG : G.LieInput) {n : ℕ} [NeZero n] {a : ℝ}
    (ha : (a : ℂ) ≠ 0) (A : Fin 4 × Site n → LieSpace hG) :
    (1 / 2 : ℝ) * (ConcretePairing.pairForm1 (a : ℂ) (valForm hG A)
      (hessLin (a : ℂ) hG ha RelativeAverage.oneC (valForm hG A))).re =
        a ^ 2 / 2 * curvatureEnergy A := by
  rw [RetainedUnit.hessLin_oneC hG ha, ← dStarD_apply, pairForm1_valForm_dStarD_oneC _ hG ha,
    curvaturePairing_self, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

omit [NeZero N] in
/-- The current of the configuration `1` of a sequence vanishes. -/
private theorem current_oneC_eq_zero (S : SeqDom) (hG : G.LieInput) :
    current (PairConcrete.aC S) hG (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) =
      0 := by
  rw [RelativeAverage.oneC_eq_one]
  exact current_one _ _

/-- The variational clause of `thm:landau-operators`(iv) at `U = 1` on the forms with values in
`𝔤`. -/
private theorem LandauOperatorsConstants.HoldsAt.dirichletHpi_oneC {K : LandauOperatorsConstants}
    {hG : G.LieInput} {S : SeqDom} {γ : ℝ} (hK : K.HoldsAt hG S RelativeAverage.oneC γ)
    {ν : LBond S → Mat} (hν : ∀ c, ν c ∈ G.lie) :
    (∀ i x, dirichletHpi hG Set.univ RelativeAverage.oneC 0 ν i x ∈ G.lie) ∧
    Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) RelativeAverage.oneC
      (dirichletHpi hG Set.univ RelativeAverage.oneC 0 ν) = ν ∧
    ∀ A : Fin 4 × Site (SequenceAverages.N0 S) → LieSpace hG,
      RetainedGauge.InLandauGauge S hG Set.univ RelativeAverage.oneC (valForm hG A) →
      Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) RelativeAverage.oneC (valForm hG A) = ν →
      valForm hG A ≠ dirichletHpi hG Set.univ RelativeAverage.oneC 0 ν →
      curvatureEnergy (projForm hG (dirichletHpi hG Set.univ RelativeAverage.oneC 0 ν)) <
        curvatureEnergy A := by
  classical
  rw [LandauOperatorsConstants.HoldsAt, current_oneC_eq_zero] at hK
  simp only [RetainedLandauOperatorsAt, RetainedUnit.moveC_truncD_zero S Set.univ] at hK
  have h := ((hK.2.2.2.2 (current_oneC_eq_zero S hG).symm).2.2.2.2
    fun _ _ ↦ G.carrier.one_mem).2.2.2.2 (fun c ↦ ν c.val) fun c ↦ hν c.val
  have hm (c : LBond S) : c ∈ retainedLayerBonds S Set.univ := ⟨trivial, trivial⟩
  have he : extendLayerData S (ΩD := Set.univ) (fun c ↦ ν c.val) = ν := by
    funext c
    simp only [extendLayerData, dite_eq_left (hm c)]
  simp only [he] at h
  clear hK
  obtain ⟨-, hlie, -, hQ, hmin⟩ := h
  refine ⟨hlie, funext fun c ↦ hQ ⟨c, hm c⟩, fun A hL hA hne ↦ ?_⟩
  have h1 := hmin (valForm hG A) ?_ (valForm_mem_lie A) hL (fun c ↦ congrFun hA c.val) hne
  · rw [← valForm_projForm_of_mem (hG := hG) hlie] at h1
    have h0 := a0_pos S
    have e (B : Fin 4 × Site (SequenceAverages.N0 S) → LieSpace hG) :=
      half_re_pairForm1_hessLin_oneC (a := a0 S) hG (PairConcrete.aC_ne S) B
    exact lt_of_mul_lt_mul_left (((e _).symm.trans_lt h1).trans_eq (e A)) (by positivity)
  · funext μ x
    simp [SequenceOperators.piF1, SequenceOperators.bondsOf,
      RelativeAverage.piProj_self hG (lie_subset_lieC (LieSpace.val_mem (hG := hG) _))]

namespace LandauOperatorsConstants.HoldsAt

variable {K : LandauOperatorsConstants} {hG : G.LieInput} {S : SeqDom} {γ : ℝ}
  (hK : K.HoldsAt hG S RelativeAverage.oneC γ)
  {ν : LBond S → Matrix (Fin N) (Fin N) ℂ}

include hK

/-- **`H(1)ν` has its values in `𝔤`** for `ν` with values in `𝔤` (Core
`thm:landau-operators`(iv)). -/
theorem dirichletHpi_oneC_mem_lie (hν : ∀ c, ν c ∈ G.lie) (i : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    dirichletHpi hG Set.univ RelativeAverage.oneC 0 ν i x ∈ G.lie :=
  (hK.dirichletHpi_oneC hν).1 i x

/-- **`Q(1)H(1) = 1`** on the data with values in `𝔤` (Core `thm:landau-operators`(iv)). -/
theorem Qseq_dirichletHpi_oneC (hν : ∀ c, ν c ∈ G.lie) :
    Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) RelativeAverage.oneC
      (dirichletHpi hG Set.univ RelativeAverage.oneC 0 ν) = ν :=
  (hK.dirichletHpi_oneC hν).2.1

/-- **`H(1)ν` is the only minimiser of `⟨∂A, ∂A⟩`** among the forms `A` with values in `𝔤` in the
Landau gauge of `1` with `Q(1)A = ν` (Core `thm:landau-operators`(iv), where at `U = 1` the energy
`½⟨A, Δ(1)A⟩` is `½a₀²⟨∂A, ∂A⟩`). -/
theorem curvatureEnergy_dirichletHpi_oneC_lt (hν : ∀ c, ν c ∈ G.lie)
    {A : Fin 4 × Site (SequenceAverages.N0 S) → LieSpace hG}
    (hL : RetainedGauge.InLandauGauge S hG Set.univ RelativeAverage.oneC (valForm hG A))
    (hA : Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) RelativeAverage.oneC (valForm hG A) = ν)
    (hne : valForm hG A ≠ dirichletHpi hG Set.univ RelativeAverage.oneC 0 ν) :
    curvatureEnergy (projForm hG (dirichletHpi hG Set.univ RelativeAverage.oneC 0 ν)) <
      curvatureEnergy A :=
  (hK.dirichletHpi_oneC hν).2.2 A hL hA hne

/-- **The bounds of the kernel of `H(1)`** (Core `thm:landau-operators`(iii),
`eq:minimiser-kernel`). -/
theorem minimiserKernelBounds_dirichletHpi_oneC :
    RetainedLandauMinimiserKernelBounds (S := S) (G := G) Set.univ RelativeAverage.oneC
      RelativeAverage.oneC (dirichletHpi hG Set.univ RelativeAverage.oneC 0) K.δ K.B K.Bβ := by
  rw [LandauOperatorsConstants.HoldsAt, current_oneC_eq_zero] at hK
  simp only [RetainedLandauOperatorsAt, RetainedUnit.moveC_truncD_zero S Set.univ] at hK
  exact hK.2.2.1.2.2.2.1

end LandauOperatorsConstants.HoldsAt

namespace DomainSeq

variable {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {p : ℕ}

omit [NeZero N] in
/-- **The averages of a sequence at `1` are the rows of the averages `Q_j`** (Core
`def:operators`(i), `prop:momentum-space`(i)): for a field `A` of the fine lattice with values in
`𝔤`, `Q(1)A` is at a bond of the layer `Γ_j` the row of `Q_j A` (`Qseq_oneC_eq_levelAverage`). -/
theorem Qseq_oneC_valForm_formCast (D : DomainSeq S e he R) (A : Fin 4 × Site S.size → LieSpace hG)
    {j : ℕ} (hj : j ≤ S.mT + S.k) {c : LBond D.toSeqDom} (hc : c.scale = j) :
    Qseq D.toSeqDom (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) RelativeAverage.oneC
        (valForm hG (formCast (LieSpace hG) D.size_eq_N0 A)) c =
      D.layerRows hG j (S.levelAverage (LieSpace hG) j hj A) c := by
  subst hc
  rw [layerRows_apply_of_scale_eq _ rfl, Site.cast_rfl]
  exact (D.Qseq_oneC_eq_levelAverage (LieSpace.val ∘ A) c).trans
    (congrFun (Scales.comp_levelAverage LieSpace.val hj A) (c.1.2.2, D.lbondSite c)).symm

/-- **Every bond of `T^{(p)}` is a bond of the layer of a full sequence of the order `p`** (Core
`eq:layers`). -/
theorem mem_layerBonds_of_isFull (D : DomainSeq S e he R) (h : D.toSeqDom.IsFull p) (hp : p ≤ S.k)
    (b : Fin 4 × Site (S.cellNum p)) : b ∈ D.layerBonds p hp :=
  (D.isLayerBond_iff hp b).1
    (h.isLayerBond_iff.2 ⟨rfl, Scales.emb_mem_T_iff.2 (CubeGrid.inLat_centre rfl _)⟩)

omit [NeZero N] in
/-- **The rows of a field of `T^{(p)}` determine it** on a full sequence of the order `p`. -/
theorem layerRows_injective_of_isFull (D : DomainSeq S e he R) (h : D.toSeqDom.IsFull p)
    (hp : p ≤ S.k) : Function.Injective (D.layerRows hG p) := fun B B' hB ↦ by
  funext b
  have hb := congrFun hB (D.toLBond hp b (D.mem_layerBonds_of_isFull h hp b))
  rw [layerRows_apply, layerRows_apply, lieRows_toLBond, lieRows_toLBond, Pi.single_eq_same,
    Pi.single_eq_same] at hb
  exact LieSpace.val_injective hb

/-- **The critical fields in the Landau gauge are `H` of their averages** (Core
`thm:landau-operators`(iv) at `U = 1`): on a full sequence of the order `p`, a field `X` of the fine
lattice with values in `𝔤` with

* `⟨∂X, ∂δ⟩ = 0` for every `δ` with `Q_p δ = 0`,
* `R(1)D^*(1)X = 0` (`RetainedGauge.InLandauGauge`),

is `H(1)ν` for the rows `ν` of `Q_p X`. Both have the average `Q_p X`; `X` minimises `⟨∂A, ∂A⟩`
among the fields of this average (`isMinOn_curvatureEnergy_iff`), and `H(1)ν` is the only minimiser
among those in the Landau gauge
(`LandauOperatorsConstants.HoldsAt.curvatureEnergy_dirichletHpi_oneC_lt`). -/
theorem dirichletHpi_layerRows_levelAverage (D : DomainSeq S e he R) (h : D.toSeqDom.IsFull p)
    (hp : p ≤ S.mT + S.k) {K : LandauOperatorsConstants} {γ : ℝ}
    (hK : K.HoldsAt hG D.toSeqDom RelativeAverage.oneC γ)
    {X : Fin 4 × Site S.size → LieSpace hG}
    (hcrit : ∀ δ, S.levelAverage (LieSpace hG) p hp δ = 0 → curvaturePairing (LieSpace hG) X δ = 0)
    (hL : RetainedGauge.InLandauGauge D.toSeqDom hG Set.univ RelativeAverage.oneC
      (valForm hG (formCast (LieSpace hG) D.size_eq_N0 X))) :
    dirichletHpi (S := D.toSeqDom) hG Set.univ RelativeAverage.oneC 0
        (D.layerRows hG p (S.levelAverage (LieSpace hG) p hp X)) =
      valForm hG (formCast (LieSpace hG) D.size_eq_N0 X) := by
  have hQ (A : Fin 4 × Site S.size → LieSpace hG) := funext fun c ↦
    D.Qseq_oneC_valForm_formCast A hp (h.scale_eq c)
  have hr (c) : D.layerRows hG p (S.levelAverage (LieSpace hG) p hp X) c ∈ G.lie :=
    lieRows_mem_lie _ c
  have hlie := hK.dirichletHpi_oneC_mem_lie hr
  have hν := hK.Qseq_dirichletHpi_oneC hr
  by_contra hne
  have hY := hK.curvatureEnergy_dirichletHpi_oneC_lt hr hL (hQ X) (Ne.symm hne)
  clear hne
  generalize dirichletHpi (S := D.toSeqDom) hG Set.univ RelativeAverage.oneC 0
    (D.layerRows hG p (S.levelAverage (LieSpace hG) p hp X)) = H at hlie hν hY
  -- `H`, read on the fine lattice, has the averages of `X`
  obtain ⟨Y, rfl⟩ : ∃ Y, H = valForm hG (formCast (LieSpace hG) D.size_eq_N0 Y) :=
    ⟨(formCast (LieSpace hG) D.size_eq_N0).symm (projForm hG H), by
      rw [LinearEquiv.apply_symm_apply, valForm_projForm_of_mem hlie]⟩
  rw [projForm_valForm, ← curvaturePairing_self, ← curvaturePairing_self,
    curvaturePairing_formCast, curvaturePairing_formCast, curvaturePairing_self,
    curvaturePairing_self] at hY
  exact hY.not_ge ((isMinOn_curvatureEnergy_iff _ X).2 hcrit
    (D.layerRows_injective_of_isFull h h.le_k ((hQ Y).symm.trans hν)))

end DomainSeq

namespace ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- **`thm:landau-operators` at `U = 1` on the torus sequences of the chain**, with constants
depending on `L` and `G` only. -/
theorem exists_eventually_holdsAt_chainTorus_one [ConnectedSpace G.carrier] :
    ∃ K : LandauOperatorsConstants, ∀ᶠ P in regime G L, ∀ n m : ℕ,
      K.HoldsAt h𝔤 (P.chainTorus n m).toSeqDom RelativeAverage.oneC 0 := by
  obtain ⟨K, a, ha, Mc, -, hK⟩ := exists_holdsOnRegularFields (G := G) h𝔤 L
  refine ⟨K, ?_⟩
  filter_upwards [eventually_le_pow_e G L Mc] with P hP n m
  have h := hK (P.chainScales_L n m) (P.chainTorus n m) hP le_rfl ha.le
    (1 : GField G _) (one_mem_regularFields le_rfl)
  rwa [mul_zero, GField.toConfig_one, Config.cast_one, ← RelativeAverage.oneC_eq_one] at h

/-- **The derivative of the lift in the Landau gauge is the minimiser `H`** (Supplement
`S-lem:top-taylor`(i), `S-lem:level-lift`(ii); Core `def:landau-operators`(iv)): in the regime, on
every torus of the chain and for every field `B` of `T^{(n+1)}`, `H(1)` of the rows of `B` is
`L^{n+1} DB_0(0)B`, read on the fine lattice of the torus sequence. The factor is the spacing of the
level in units of that of the fine lattice, since the lift is `a₀𝓗` and the average `Q(1)𝓗` is
`a_{n+1}⁻¹B`.

`DB_0(0)B` is critical (`curvaturePairing_fderiv_landauLift_eq_zero`) and in the Landau gauge
(`eventually_inLandauGauge_fderiv_landauLift`), and `L^{n+1}Q_{n+1}DB_0(0)B = B`
(`eventually_smul_levelAverage_fderiv_landauLift`), so
`DomainSeq.dirichletHpi_layerRows_levelAverage` applies. -/
theorem eventually_dirichletHpi_layerRows_eq [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤,
        dirichletHpi (S := (P.chainTorus n m).toSeqDom) h𝔤 Set.univ RelativeAverage.oneC 0
            ((P.chainTorus n m).layerRows h𝔤 (n + 1) B) =
          valForm h𝔤 (formCast (LieSpace h𝔤) (P.chainTorus n m).size_eq_N0
            (((L ^ (n + 1) : ℕ) : ℝ) • fderiv ℝ (P.landauLift n m) 0 B)) := by
  obtain ⟨K, hK⟩ := exists_eventually_holdsAt_chainTorus_one (G := G) (L := L)
  filter_upwards [hK, eventually_smul_levelAverage_fderiv_landauLift,
    curvaturePairing_fderiv_landauLift_eq_zero, eventually_inLandauGauge_fderiv_landauLift]
    with P hK hQ hcrit hL n m B
  set a : ℝ := ((L ^ (n + 1) : ℕ) : ℝ)
  have hX : fderiv ℝ (P.landauLift n m) 0 (a • B) = a • fderiv ℝ (P.landauLift n m) 0 B :=
    map_smul _ _ _
  have hB := (congrArg ((P.chainScales n m).levelAverage (LieSpace h𝔤) (n + 1)
    ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _))) hX).trans
      ((map_smul _ _ _).trans (hQ n m B))
  have h := (P.chainTorus n m).dirichletHpi_layerRows_levelAverage
    (DomainSeq.isFull_toSeqDom_torus _) _ (hK n m) (hcrit n m _) (hL n m (a • B))
  exact (congrArg (fun B' ↦ dirichletHpi (S := (P.chainTorus n m).toSeqDom) h𝔤 Set.univ
    RelativeAverage.oneC 0 ((P.chainTorus n m).layerRows h𝔤 (n + 1) B')) hB.symm).trans
      (h.trans (congrArg (fun X ↦ valForm h𝔤 (formCast (LieSpace h𝔤)
        (P.chainTorus n m).size_eq_N0 X)) hX))

end ZeroCouplingSetting

end CoreLean.WilsonLoop
