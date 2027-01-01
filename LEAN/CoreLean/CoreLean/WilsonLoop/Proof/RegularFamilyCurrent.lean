module

public import CoreLean.WilsonLoop.Core.ArtefactIncrementSums
public import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalComparison
public import CoreLean.WilsonLoop.Core.MovedFamilies
public import CoreLean.WilsonLoop.Proof.RegularFamilyLocalData
import CoreLean.WilsonLoop.Core.ChangeOfBaseDefectForms

/-!
# The comparison at a real point of a regular family

## Main definitions

* `IsLocalShift.twoRunSiteFactor`: the site factors `v_U(A')` on the finest lattice of run A.
* `IsLocalShift.IsRealPointDefect`: the clauses of `lem:regular-real-points`(iii) for given
  correction forms: their five bounds, the site factors with the bound of `v - 1`, the first entry,
  the current and the three forms of the quadruple.

## Main statements

* `IsLocalShift.toSecondEntryForms_pullForms_torusLiftT` and
  `IsLocalShift.second_pullForms_torusLiftT` identify the forms and the current of the pull-back
  with those of the three averages at the same configuration.
* `IsLocalShift.exists_comparison_pullForms` is the comparison of `lem:change-of-base`(iii) for the
  forms of the two pull-backs.
* `IsLocalShift.exists_isRealPointDefect_of_data` gives the correction forms from fixed data of the
  change of base.
* `IsLocalShift.exists_current_defect_of_isRegularFamily` gives them at every real parameter in
  `[-2, 2]` of a regular family, with constants chosen before the family.

## Implementation notes

The local change of base reads the field and move only near the sites of `X`. Its comparison
supplies one triple of correction forms for all the identities and the estimates. The two
transposed torus lifts use the moved and original configurations respectively.

## References

Supplement `eq:pull-back`, `def:regular-families`, `lem:change-of-base`(i), (iii),
`eq:regular-conditions`, `lem:regular-real-points`(iii).
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  PairConcrete WilsonLoop WilsonLoop.ChangeOfBase

variable {N : ℕ}

/-- The configuration `V = e^{ia₀Y_U(A')}M(U)` of the data of the change of base is that of the
pull-back of `F` over `U` (Supplement `lem:change-of-base`, `eq:pull-back`) at the sites of `S` and
next to them, if the field and the move of the data agree with those of `F` on the fine set.
Any linear map `Lt` may replace `𝓛ᵀ` since it enters only the current. -/
theorem WilsonLoop.ChangeOfBase.Data.V_eq_cfg_pullForms_linearMap {G : GaugeGroup N} {A : SeqDom}
    [NeZero (hS A)] [NeZero A.mT] {s : A.IsLocalShift}
    {β c : ℝ} {U : Config N (SequenceAverages.N0 s.fine)} {F : BaseForms N s.fine}
    (D : ChangeOfBase.Data (h := hS A) (m := A.mT) (k := A.k) G β c)
    (Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A))
    (hU : EqOnBondsIn D.X D.U U) (hA : EqOnBondsIn D.X D.A F.A)
    {y : Site (SequenceAverages.N0 A)}
    (hy : y.cast (nn_succ_succ (hS A) A.mT A.k 0).symm ∈ D.nbhd) (μ : Fin 4) :
    D.V μ (y.cast (nn_succ_succ (hS A) A.mT A.k 0).symm) =
      (s.pullForms U Lt F).cfg (s.twoRunAverage U) μ y := by
  have := neZero_hS s.fine
  have := neZero_mT s.fine
  obtain ⟨hM, -, hY⟩ := ((D.local_firstAverages_eq U F.A hU hA).2 _ hy).2 μ
  have ha : ((ChangeOfBase.grid (hS A) A.mT (A.k + 1)).spacing 0 : ℂ) = aC s.fine :=
    grid_spacing_zero_seq s.fine
  rw [ha] at hY
  rw [BaseForms.cfg, expMul_aC, Lattices.SeqDom.IsLocalShift.pullForms_A,
    Data.V, grid_spacing_zero_seq A, ha]
  refine (expMul_aC (S := A) _ _ μ y).trans ?_
  exact congrArg₂ (fun Y W ↦ expU (Complex.I • aC A • Y) * W) hY hM

/-- Supplement `lem:change-of-base`, `eq:pull-back` for the torus lift at `U`. -/
theorem WilsonLoop.ChangeOfBase.Data.V_eq_cfg_pullForms {G : GaugeGroup N} {A : SeqDom}
    [NeZero (hS A)] [NeZero A.mT] {s : A.IsLocalShift}
    {β c : ℝ} {U : Config N (SequenceAverages.N0 s.fine)} {F : BaseForms N s.fine}
    (D : ChangeOfBase.Data (h := hS A) (m := A.mT) (k := A.k) G β c)
    (hU : EqOnBondsIn D.X D.U U) (hA : EqOnBondsIn D.X D.A F.A)
    {y : Site (SequenceAverages.N0 A)}
    (hy : y.cast (nn_succ_succ (hS A) A.mT A.k 0).symm ∈ D.nbhd) (μ : Fin 4) :
    D.V μ (y.cast (nn_succ_succ (hS A) A.mT A.k 0).symm) =
      (s.pullForms U (s.torusLiftT U) F).cfg (s.twoRunAverage U) μ y :=
  D.V_eq_cfg_pullForms_linearMap (s.torusLiftT U) hU hA hy μ

namespace Lattices.SeqDom.IsLocalShift

/-- In Supplement `eq:pull-back`, the forms `Π𝔰` of the pull-back with the torus lift at `U` are
the three averaged forms at `U`. -/
theorem toSecondEntryForms_pullForms_torusLiftT {A : SeqDom} (s : A.IsLocalShift)
    (U : Config N (SequenceAverages.N0 s.fine)) (F : BaseForms N s.fine) :
    (s.pullForms U (s.torusLiftT U) F).toSecondEntryForms =
      averageForms (h := hS A) (m := A.mT) (k := A.k) U F.toSecondEntryForms := by
  refine SecondEntryForms.ext ?_ ?_ ?_
  · rw [BaseForms.toSecondEntryForms_K, pullForms_K, firstQ2_apply]
    rfl
  · rw [BaseForms.toSecondEntryForms_ψ, pullForms_ψ, firstQp_apply]
    rfl
  rw [BaseForms.toSecondEntryForms_p, pullForms_p,
    averageForms_p (h := hS A) (m := A.mT) (k := A.k) U F.toSecondEntryForms,
    BaseForms.toSecondEntryForms_p]
  funext μ y
  obtain ⟨z, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) y
  exact s.torusLiftT_apply_cast U F.p μ z

/-- In Supplement `eq:pull-back`, the three averaged forms with the torus lift at `U`
give the same second entry in the grid and sequence notation, at any coarse field `V`. -/
theorem second_pullForms_torusLiftT {A : SeqDom} (s : A.IsLocalShift)
    (U : Config N (SequenceAverages.N0 s.fine)) (F : BaseForms N s.fine)
    (V : Config N (SequenceAverages.N0 A)) :
    (s.pullForms U (s.torusLiftT U) F).second V =
      (averageForms (h := hS A) (m := A.mT) (k := A.k) U F.toSecondEntryForms).secondEntry
        (aC A) V := by
  rw [← toSecondEntryForms_pullForms_torusLiftT]
  rfl

/-- **The site factors `v_U(A')` on `T^{(0)}`** (Core `eq:site-factor`, in Supplement
`lem:change-of-base`): at the site `y`, the factor of the move `a_{-1}A'` over `U` at the centre of
the block of `y` in the finest lattice of run B. -/
@[expose] noncomputable def twoRunSiteFactor {A : SeqDom} (s : A.IsLocalShift)
    (U : Config N (SequenceAverages.N0 s.fine)) (A' : Form1 N (SequenceAverages.N0 s.fine))
    (y : Site (SequenceAverages.N0 A)) : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  RelativeAverage.siteFactor U (aC s.fine • A')
    ((MultiscaleAverages.firstGrid (hS A) A.mT A.k).centre y) (hS A)

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The comparison at a real point of a regular family** (Supplement
`lem:regular-real-points`(iii)) for the forms `F = (A', 𝔰)` of the point over the gauge field `U`
and correction forms `D = 𝔰^Δ`. Write `U' = e^{ia_{-1}A'}U`, `𝔰''` for the forms `𝔰` read at `U'`
(`BaseForms.atCfg`), `Ũ = M(U)`, `v = v_U(A')` and `P` for the forms `(Y_U(A'), Π𝔰)` of the
pull-back. The five numbers of `D` on `X` at scale `j` are at most `γ`, and `v - 1` is at most `δ`
on `X`. The last five fields say that the configuration, the second entry and the three forms of
run A formed at `U'` from `𝔰''` are the transforms by `v` of those of the pair with the forms
`P + D` over `Ũ`, at the sites of `X` and the bonds starting there. -/
structure IsRealPointDefect {A : SeqDom} [NeZero (hS A)] [NeZero A.mT] (s : A.IsLocalShift)
    (β : ℝ) (X : Set (Tor (ellT A.L A.mT))) (j : ℕ) (γ δ : ℝ)
    (U : Config N (SequenceAverages.N0 s.fine)) (F : BaseForms N s.fine) (D : BaseForms N A) :
    Prop where
  /-- The correction does not move the configuration. -/
  A_eq_zero : D.A = 0
  /-- The five numbers of `𝔰^Δ` with the transports of `M(U)`. -/
  forms : DivergenceFormsOn A hG β X (s.twoRunAverage U) j γ (D.second (s.twoRunAverage U))
    D.K D.ψ D.p
  /-- The current of `𝔰^Δ` has its values in `𝔤ᶜ` on the bonds of `X`. -/
  second_mem : ∀ b : XBonds A X, restrictForm A X (D.second (s.twoRunAverage U)) b ∈ G.lieC
  /-- The site factors have their values in `G`. -/
  factor_mem : ∀ y ∈ fineSet A X, s.twoRunSiteFactor U F.A y ∈ G.carrier
  /-- The bound of `v - 1`. -/
  norm_factor_sub_one_le : ∀ y ∈ fineSet A X,
    ‖(s.twoRunSiteFactor U F.A y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ δ
  /-- The first entry `M(U') = V^v`, with `V = e^{ia₀Y_U(A')}M(U)`. -/
  average_eq : ∀ y ∈ fineSet A X, ∀ μ, s.twoRunAverage (F.cfg U) μ y =
    ((s.pullForms U (s.torusLiftT U) F).cfg (s.twoRunAverage U)).gauge
      (s.twoRunSiteFactor U F.A) μ y
  /-- The second entry of run A at `U'`. -/
  second_eq : ∀ y ∈ fineSet A X, ∀ μ,
    (s.pullForms (F.cfg U) (s.torusLiftT (F.cfg U)) (F.atCfg U)).second
        (s.twoRunAverage (F.cfg U)) μ y =
      Ad (s.twoRunSiteFactor U F.A y)
        (((s.pullForms U (s.torusLiftT U) F).second (s.twoRunAverage U) +
          D.second (s.twoRunAverage U)) μ y)
  /-- The average of `K` at `U'`, for two different directions. -/
  K_eq : ∀ y ∈ fineSet A X, ∀ μ ν, μ ≠ ν →
    (s.pullForms (F.cfg U) (s.torusLiftT (F.cfg U)) (F.atCfg U)).K μ ν y =
      Ad (s.twoRunSiteFactor U F.A y)
        (((s.pullForms U (s.torusLiftT U) F).K + D.K) μ ν y)
  /-- The average of `ψ` at `U'`. -/
  ψ_eq : ∀ y ∈ fineSet A X,
    (s.pullForms (F.cfg U) (s.torusLiftT (F.cfg U)) (F.atCfg U)).ψ y =
      Ad (s.twoRunSiteFactor U F.A y) (((s.pullForms U (s.torusLiftT U) F).ψ + D.ψ) y)
  /-- The third form `𝓛(U')ᵀp''` at `U'`: on the right is the third form of the forms `P + D`
  over `M(U)`, read at their configuration `V`. -/
  p_eq : ∀ y ∈ fineSet A X, ∀ μ,
    (s.pullForms (F.cfg U) (s.torusLiftT (F.cfg U)) (F.atCfg U)).p μ y =
      Ad (s.twoRunSiteFactor U F.A y)
        ((((s.pullForms U (s.torusLiftT U) F).comb 1 D).atCfg (s.twoRunAverage U)).p μ y)

variable {hG}

omit [NeZero N] in
/-- **The comparison of the change of base for the forms of two pull-backs** (Supplement
`lem:change-of-base`(iii), for `lem:regular-real-points`(iii)): `Data.comparison_of_local` with
the averages written as the forms of the pull-backs at `U` and at `U' = e^{ia_{-1}A'}U`. The field,
the move and the forms of the data agree with those of `F` over `U` on the fine set, the diagonal
of `K` excepted, and `Y` is a set of sites of `T^{(0)}` in `S`. The comparison of the data is
assumed here (expected from `lem:change-of-base`(iii)). -/
theorem exists_comparison_pullForms {A : SeqDom} [NeZero (hS A)] [NeZero A.mT]
    {s : A.IsLocalShift} {Y : Set (Site (SequenceAverages.N0 A))} {β c C : ℝ}
    {U : Config N (SequenceAverages.N0 s.fine)} {F : BaseForms N s.fine}
    (D : ChangeOfBase.Data (h := hS A) (m := A.mT) (k := A.k) G β c)
    (hF : D.F = F.toSecondEntryForms.offDiag)
    (hU : EqOnBondsIn D.X D.U U) (hA : EqOnBondsIn D.X D.A F.A)
    (hY : ∀ y ∈ Y, y.cast (nn_succ_succ (hS A) A.mT A.k 0).symm ∈ D.S)
    (hcomp : D.Comparison C) :
    ∃ Δ : SecondEntryForms N (SequenceAverages.N0 A),
      Δ.IsFormOf G (aC A) D.avgU Finset.univ
        (fun b ↦ Δ.secondEntry (aC A) D.avgU b.1.1 b.1.2) ∧
      Δ.IsOfSizeOn (S := ChangeOfBase.grid (hS A) A.mT A.k) D.avgU Finset.univ Finset.univ D.j β
        (C * ((ChangeOfBase.grid (hS A) A.mT A.k).spacing 0 /
          (ChangeOfBase.grid (hS A) A.mT A.k).spacing D.j) ^ min β (1 - β) * D.ρ * D.γ) ∧
      ∀ y ∈ Y, ∀ μ,
        (s.pullForms (F.cfg U) (s.torusLiftT (F.cfg U)) (F.atCfg U)).second
            (s.twoRunAverage (F.cfg U)) μ y =
          Ad (s.twoRunSiteFactor U F.A y)
            (((s.pullForms U (s.torusLiftT U) F).second (s.twoRunAverage U) +
              Δ.secondEntry (aC A) (s.twoRunAverage U)) μ y) ∧
        (∀ ν, μ ≠ ν → (s.pullForms (F.cfg U) (s.torusLiftT (F.cfg U)) (F.atCfg U)).K μ ν y =
          Ad (s.twoRunSiteFactor U F.A y)
            (((s.pullForms U (s.torusLiftT U) F).K + Δ.K) μ ν y)) ∧
        (s.pullForms (F.cfg U) (s.torusLiftT (F.cfg U)) (F.atCfg U)).ψ y =
          Ad (s.twoRunSiteFactor U F.A y) (((s.pullForms U (s.torusLiftT U) F).ψ + Δ.ψ) y) ∧
        (s.pullForms (F.cfg U) (s.torusLiftT (F.cfg U)) (F.atCfg U)).p μ y =
          Ad (s.twoRunSiteFactor U F.A y)
            ((((s.pullForms U (s.torusLiftT U) F).toSecondEntryForms + Δ).atConfig (aC A)
              (s.twoRunAverage U)
              ((s.pullForms U (s.torusLiftT U) F).cfg (s.twoRunAverage U))).p μ y) := by
  have := neZero_hS s.fine
  have := neZero_mT s.fine
  have ha : ((ChangeOfBase.grid (hS A) A.mT (A.k + 1)).spacing 0 : ℂ) = aC s.fine :=
    grid_spacing_zero_seq s.fine
  obtain ⟨Δ, hform, hsize, H⟩ :=
    D.comparison_of_local U F.A F.toSecondEntryForms hF hU hA hcomp
  rw [grid_spacing_zero_seq A] at hform
  refine ⟨Δ, hform, hsize, fun y hy μ ↦ ?_⟩
  have h := H _ (hY y hy) μ
  have hv : D.v (y.cast (nn_succ_succ (hS A) A.mT A.k 0).symm) = s.twoRunSiteFactor U F.A y := by
    have hv := ((D.local_firstAverages_eq U F.A hU hA).2 _ (D.mem_nbhd (hY y hy))).1
    rw [ha] at hv
    exact hv
  rw [ha, grid_spacing_zero_seq A, hv] at h
  obtain ⟨hJ, hK, hψ, hp⟩ := h
  -- The averages of the comparison are the forms of the pull-backs at `U` and at `U'`.
  have eK (W) (T : BaseForms N s.fine) : (s.pullForms W (s.torusLiftT W) T).K =
      (averageForms (h := hS A) (m := A.mT) (k := A.k) W T.toSecondEntryForms).K :=
    congrArg SecondEntryForms.K (s.toSecondEntryForms_pullForms_torusLiftT W T)
  have eψ (W) (T : BaseForms N s.fine) : (s.pullForms W (s.torusLiftT W) T).ψ =
      (averageForms (h := hS A) (m := A.mT) (k := A.k) W T.toSecondEntryForms).ψ :=
    congrArg SecondEntryForms.ψ (s.toSecondEntryForms_pullForms_torusLiftT W T)
  have ep (W) (T : BaseForms N s.fine) : (s.pullForms W (s.torusLiftT W) T).p =
      (averageForms (h := hS A) (m := A.mT) (k := A.k) W T.toSecondEntryForms).p :=
    congrArg SecondEntryForms.p (s.toSecondEntryForms_pullForms_torusLiftT W T)
  refine ⟨?_, fun ν hν ↦ ?_, ?_, ?_⟩
  · rw [second_pullForms_torusLiftT, second_pullForms_torusLiftT]
    have hadd := (averageForms (h := hS A) (m := A.mT) (k := A.k) U
      F.toSecondEntryForms).secondEntry_add Δ (aC A) (s.twoRunAverage U)
    refine hJ.trans ?_
    exact congrArg (fun J : Form1 N (SequenceAverages.N0 A) ↦
      Ad (s.twoRunSiteFactor U F.A y) (J μ y)) hadd
  · rw [eK, eK]
    exact hK ν hν
  · rw [eψ, eψ]
    exact hψ
  · have hV := congrArg (fun T : SecondEntryForms N (nn (hS A) A.mT (A.k + 1) 1) ↦
      Ad (s.twoRunSiteFactor U F.A y) (T.p μ (y.cast (nn_succ_succ (hS A) A.mT A.k 0).symm)))
      (SecondEntryForms.atConfig_eq (averageForms (h := hS A) (m := A.mT) (k := A.k) U
        F.toSecondEntryForms + Δ) (aC A) (s.twoRunAverage U)
        (expMul (aC A) (firstMovedField U (aC s.fine) F.A) (s.twoRunAverage U)))
    have hp' := hp.trans hV.symm
    rw [ep, BaseForms.toSecondEntryForms_atCfg, toSecondEntryForms_pullForms_torusLiftT]
    have e : averageForms (h := hS A) (m := A.mT) (k := A.k) (F.cfg U)
          (F.toSecondEntryForms.atConfig (aC s.fine) U (F.cfg U)) =
        averageForms (h := hS A) (m := A.mT) (k := A.k) (expMul (aC s.fine) F.A U)
          (F.toSecondEntryForms.atConfig (aC s.fine) U (expMul (aC s.fine) F.A U)) := rfl
    exact (congrArg (fun T : SecondEntryForms N (SequenceAverages.N0 A) ↦ T.p μ y) e).trans hp'

/-- **The comparison at a real point from the data of the change of base** (Supplement
`lem:regular-real-points`(iii)). The field and the move of the data agree with `U` and `A'` on the
bonds of the fine set, the forms of the data are `𝔰` with the diagonal of `K` set to `0`, the set
`S` contains the sites of `X`, and `ϱ = α₁/2`, `γ_𝔰 = α₀/2`. The properties of the site factors and
of the averages and the comparison of the data are assumed here (expected from
`lem:change-of-base`(i) and (iii)). -/
theorem exists_isRealPointDefect_of_data {A : SeqDom} [NeZero (hS A)] [NeZero A.mT]
    {s : A.IsLocalShift} {X : Set (Tor (ellT A.L A.mT))} {α₀ α₁ β c C C₁ : ℝ}
    {U : Config N (SequenceAverages.N0 s.fine)} {F : BaseForms N s.fine}
    (D : ChangeOfBase.Data (h := hS A) (m := A.mT) (k := A.k) G β c) (hj : D.j ≤ A.k)
    (hC₁ : 0 ≤ C₁) (hρ : D.ρ = α₁ / 2) (hγ : D.γ = α₀ / 2)
    (hF : D.F = F.toSecondEntryForms.offDiag)
    (hU : EqOnBondsIn D.X D.U U) (hA : EqOnBondsIn D.X D.A F.A)
    (hX : ∀ y ∈ fineSet A X, y.cast (nn_succ_succ (hS A) A.mT A.k 0).symm ∈ D.S)
    (hmem : ∀ z ∈ D.nbhd, ∀ ν, D.avgU ν z ∈ G.carrier)
    (hv : ∀ z ∈ D.nbhd, D.v z ∈ G.carrier ∧
      ‖(D.v z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        C₁ * (ChangeOfBase.grid (hS A) A.mT (A.k + 1)).spacing 0 * ‖D.A‖ ∧
      ∀ μ, D.avgMoved μ z = D.V.gauge D.v μ z)
    (hcomp : D.Comparison C) :
    ∃ Δ : BaseForms N A, s.IsRealPointDefect hG β X D.j
      (C * α₁ * (a0 A / sp A.L A.k D.j) ^ min β (1 - β) * α₀ / 4)
      (C₁ / 2 * (a0 s.fine / sp A.L A.k D.j) * α₁) U F Δ := by
  have ha : (ChangeOfBase.grid (hS A) A.mT (A.k + 1)).spacing 0 = a0 s.fine :=
    have := neZero_hS s.fine
    have := neZero_mT s.fine
    Complex.ofReal_injective (grid_spacing_zero_seq s.fine)
  have hsp : (ChangeOfBase.grid (hS A) A.mT (A.k + 1)).spacing (D.j + 1) = sp A.L A.k D.j :=
    have := neZero_hS s.fine
    have := neZero_mT s.fine
    (grid_spacing_seq s.fine (D.j + 1)).trans (A.sp_shift D.j)
  have hbound : C₁ * (ChangeOfBase.grid (hS A) A.mT (A.k + 1)).spacing 0 * ‖D.A‖ ≤
      C₁ / 2 * (a0 s.fine / sp A.L A.k D.j) * α₁ := by
    have hmove := D.move
    rw [hsp, hρ, mul_comm, ← le_div_iff₀ (Lattices.sp_pos A.Lpos D.j)] at hmove
    rw [ha]
    calc C₁ * a0 s.fine * ‖D.A‖ ≤ C₁ * a0 s.fine * (α₁ / 2 / sp A.L A.k D.j) :=
          mul_le_mul_of_nonneg_left hmove (mul_nonneg hC₁ (a0_pos s.fine).le)
      _ = _ := by ring
  have hlocal := (D.local_firstAverages_eq U F.A hU hA).2
  rw [ha] at hlocal
  -- The site factors of the data are those of the family at the sites next to `X` as well.
  have hfactor (z) (hz : z ∈ D.nbhd) :
      D.v z = s.twoRunSiteFactor U F.A (z.cast (nn_succ_succ (hS A) A.mT A.k 0)) :=
    (hlocal z hz).1
  have hfactor' (y) (hy : y ∈ fineSet A X) := hfactor _ (D.mem_nbhd (hX y hy))
  simp only [Site.cast_cast_symm] at hfactor'
  obtain ⟨Δ, hform, hsize, H⟩ := exists_comparison_pullForms D hF hU hA hX hcomp
  exact ⟨{ A := 0, K := Δ.K, ψ := Δ.ψ, p := Δ.p },
    { A_eq_zero := rfl
      forms := Data.divergenceFormsOn_twoRunAverage_quarter hG hj hU hX hρ hγ hform hsize
      second_mem := Data.restrictForm_secondEntry_twoRunAverage_mem_lieC hG hU hX hmem hform
      factor_mem := fun y hy ↦ hfactor' y hy ▸ (hv _ (D.mem_nbhd (hX y hy))).1
      norm_factor_sub_one_le := fun y hy ↦
        hfactor' y hy ▸ (hv _ (D.mem_nbhd (hX y hy))).2.1.trans hbound
      average_eq := fun y hy μ ↦ by
        have hz := D.mem_nbhd (hX y hy)
        have hM' := ((hlocal _ hz).2 μ).2.1
        have h := (hv _ hz).2.2 μ
        rw [hM', Config.gauge, hfactor' y hy, hfactor _ (D.add_mem_nbhd (hX y hy) μ),
          Site.cast_add, Site.cast_unit, Site.cast_cast_symm, D.V_eq_cfg_pullForms hU hA hz] at h
        exact h
      second_eq := fun y hy μ ↦ (H y hy μ).1
      K_eq := fun y hy μ ↦ (H y hy μ).2.1
      ψ_eq := fun y hy ↦ (H y hy 0).2.2.1
      p_eq := fun y hy μ ↦ by
        rw [BaseForms.atCfg_p_comb_one rfl]
        exact (H y hy μ).2.2.2 }⟩

variable (hG)

/-- **The comparison at the real points of a regular family** (Supplement
`lem:regular-real-points`(iii)) under `eq:regular-conditions`. The radius `r` is chosen for the
group, the number `C₁` of the site factors for the group and the block size, and the numbers `c`
and `C` after the exponent `β` and the ceiling `t₀`, all before the sequence of domains, the scale
`j`, the set `X`, the family and the parameter. At each real parameter in `[-2, 2]` there are
correction forms for which the clauses of `IsRealPointDefect` hold at the exponent `β = β_d` of run
B: the five bounds with the number `C α₁ (a₀/a_j)^{min(β,1-β)} α₀/4`, the bound
`½C₁(a_{-1}/a_j)α₁` of `v - 1`, the first entry `M(U') = V^v`, the current and the three forms of
the quadruple, all with the same correction forms and the same site factors. The identities of `K`
are for two different directions. That the pairs with a complex multiple of the correction
represent the space of pairs is not stated here (`IsRegularFamily.pullBack_rep_comb_of_univ`). -/
theorem exists_current_defect_of_isRegularFamily (hGc : IsClosed G.mats) :
    ∃ r > (0 : ℝ), ∀ (h : ℕ) [NeZero h], ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (β t₀ : ℝ),
    β ∈ Set.Ioo (0 : ℝ) 1 → 0 < t₀ → ∃ c C : ℝ, c ∈ Set.Ioc (0 : ℝ) t₀ ∧ 4 ≤ C ∧
    ∀ {A : SeqDom} [NeZero (hS A)] [NeZero A.mT] (_ : hS A = h)
      (s : A.IsLocalShift) (QA : PairSetting hG A) (QB : PairSetting hG s.fine)
      (j : ℕ) (X : Set (Tor (ellT A.L A.mT))) (α₀ α₁ αr : ℝ)
      (U : Config N (SequenceAverages.N0 s.fine)) (F : ℂ → BaseForms N s.fine) (t : ℝ),
      QB.βd = β → s.IsRegularFamily QA QB (s.torusLiftT U) j X α₀ α₁ αr U F →
      1 ≤ j → j ≤ A.k → 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ αr →
      RegularConditions N A.L r c C α₁ αr → t ∈ Set.Icc (-2 : ℝ) 2 →
      ∃ D : BaseForms N A, s.IsRealPointDefect hG β X j
        (C * α₁ * (a0 A / sp A.L A.k j) ^ min β (1 - β) * α₀ / 4)
        (C₁ / 2 * (a0 s.fine / sp A.L A.k j) * α₁) U (F t) D := by
  classical
  obtain ⟨r, hr, Hdata⟩ := exists_changeOfBase_data_of_isRegularFamily hGc
  refine ⟨r, hr, fun h _ ↦ ?_⟩
  obtain ⟨d, hd, Hmem⟩ := exists_averages_mem G hGc h
  obtain ⟨d', C₁, hd', hC₁, Hv⟩ := exists_average_nbhd G hGc h
  refine ⟨C₁, hC₁, fun β t₀ hβ ht₀ ↦ ?_⟩
  obtain ⟨c, C, ⟨hc, hcd⟩, hC, Hcomp⟩ :=
    exists_changeOfBase_forms G hGc h hβ (lt_min ht₀ (lt_min hd hd'))
  obtain ⟨hct, hcd, hcd'⟩ : c ≤ t₀ ∧ c ≤ d ∧ c ≤ d' := by simpa only [le_min_iff] using hcd
  refine ⟨c, C, ⟨hc, hct⟩, hC, ?_⟩
  intro A _ _ hh s QA QB j X α₀ α₁ αr U F t hβd hreg hj hjk h₀ h₁ hαr hR ht
  subst h
  -- Use every site of `X` as a centre for the local change of base.
  have hY (y) (hy : y ∈ (fineSet A X).toFinset) : A.ef y ∈ X :=
    show y ∈ fineSet A X from Set.mem_toFinset.mp hy
  obtain ⟨D, rfl, hS', hX, hρ, hγ, hF, -, hU, hA, -⟩ :=
    Hdata s (fineSet A X).toFinset t hreg hj hjk h₀ h₁ hαr hR ht hY β (.inl hβd.symm)
  rw [← hX] at hU hA
  refine exists_isRealPointDefect_of_data D hjk hC₁ hρ hγ hF hU hA (fun y hy ↦ ?_)
    (fun z hz ν ↦ (Hmem hc hcd D z hz ν).1) (Hv hc hcd' D) (Hcomp D)
  rw [hS']
  exact Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hy)

end Lattices.SeqDom.IsLocalShift

end CoreLean
