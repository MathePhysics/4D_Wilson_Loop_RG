module

public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined

/-!
# The averages of the minimiser at complex data are its data

The minimiser `U^{ax}_{Y'}(𝖣)` at data `𝖣` with values in `G` has the averages `𝖣` on the bonds of
the layers in the support, by the definition of a minimiser.  At complex data it is the continuation
of this configuration as a holomorphic function of the data (Core, the remark after
`def:chain-pair`), and so its averages are the data there too: "since `c₃` is a holomorphic function
of its data which has these averages at real data" (Core, the proof of
`prop:second-configuration`).  The averages are holomorphic on the whole polydisc of the rows, and
two functions which are holomorphic there and agree at the rows with values in `𝔤` are equal.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_complexAverages_minimiserAt_eq`.

## Implementation notes

The statement asks that the polydisc of the background field at the centre is small, `B₆ρ ≤ c`, for
a number `c` which depends on `G`, `r` and `L` only.  In the Core the radius `ρ` of the polydisc is
a number which `L` and `G` fix (`thm:background-field`), and it can be taken as small.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:second-configuration` (the proof),
  `def:chain-pair`(ii), `thm:background-field`(ii), `lem:average-domain`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open AverageHolo RetainedVariational SequenceIndex SupportField WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] [CompactSpace G.carrier] in
/-- Rows on the bonds of the layers with values in `𝔤` are the rows of a field of `𝔤` on the
lattices `T^{(j)}`. -/
theorem exists_lieRows_eq {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq S e he R} {hG : G.LieInput} {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    (hB : ∀ c, B c ∈ G.lie) :
    ∃ B' : (j : ℕ) → Fin 4 × Site (S.cellNum j) → GaugeGroup.LieSpace hG,
      D.lieRows hG B' = B := by
  classical
  refine ⟨fun j b ↦ if h : ∃ hj, b ∈ D.layerBonds j hj then
    GaugeGroup.LieSpace.mk (B (D.toLBond h.1 b h.2)) (hB _) else 0, funext fun c ↦ ?_⟩
  obtain ⟨⟨j, b, hb⟩, rfl⟩ := D.layerBondEquiv.surjective c
  rw [layerBondEquiv_apply, lieRows_toLBond, dite_eq_left_of_eq_true (eq_true ⟨_, hb⟩)]
  rfl

/-- **The averages of the minimiser at complex data are its data** (Core, the proof of
`prop:second-configuration`: "the averages of `c₃` on the bonds of the layers […] are its data,
since `c₃` is a holomorphic function of its data which has these averages at real data"): there is
`c > 0`, depending on `G`, `r` and `L` only, such that at a centre `Z` which is a base of the
background field on `W` with `a^v_0 ≤ c` and with a small polydisc, `ρ ≤ c` and `B₆ρ ≤ c`, and at
data `𝖣` at which the minimiser is defined, `M^i(U^{ax}_W(𝖣))(b) = 𝖣(b)` at the bonds `b` of the
layers whose blocks lie in `W`. -/
theorem exists_complexAverages_minimiserAt_eq {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ (W : Finset (Site S.size)), D.HasCollar W → ∀ (a₀v : ℝ) (Z : MinimiserCentre G S),
      0 ≤ a₀v → a₀v ≤ c → 0 ≤ Z.bound → Z.radius ≤ c → Z.bound * Z.radius ≤ c →
      ∀ V : ComplexData N S, D.IsMinimiserAtDefined hG W a₀v Z V →
      ∀ i hi, ∀ b ∈ D.layerBonds i hi, S.bondCells hi b ⊆ W →
        S.complexAverages (D.minimiserAt hG W Z V) i b.1 b.2 = V i b.1 b.2 := by
  obtain ⟨c₁, hc₁, hdef⟩ :=
    exists_isAverageDefined_complexAxialMinimiser (G := G) hG L
  obtain ⟨c₃, hc₃, hmin⟩ := exists_isComplexAxialMinimiserDefined (G := G) hG L
  obtain ⟨c₂, hc₂, havg⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  refine ⟨min (min c₁ (min c₂ c₃)) (min (regAvgSmallConst G r L) (1 / 2)),
    lt_min (lt_min hc₁ (lt_min hc₂ hc₃))
      (lt_min (regAvgSmallConst_pos G hr.pos hL) (by norm_num)), ?_⟩
  intro S hS hmT e he R _ D hRM W hW a₀v Z ha₀ hac hB₆ hρ hBρ V hV i hi b hb hbW
  subst hS
  simp only [le_min_iff] at hac hρ hBρ
  have hbase := hV.isSupportBackgroundBase
  set V₀ := Z.data.toLayer D
  set V' := (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V Z.data.toComplex).toLayer D
    with hV'
  have hbΩ : b ∈ S.bondsMeeting i hi (D.Ω i) :=
    Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1
  have hbc := S.centre_mem_bondCells_left hi b
  have hbc' := S.centre_mem_bondCells_right hi b
  have hlog : Z.radius < Real.log 2 := hρ.2.2.trans_lt (by linarith [Real.log_two_gt_d9])
  have hρ₀ : 0 ≤ Z.radius := (norm_nonneg _).trans hV.layerRows_mem.2
  -- the data `e^{iB}V₀` of the rows `B` of the polydisc
  have hrows {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} (hB : ‖B‖ ≤ Z.radius) :
      WilsonLoop.layerRows (retainedBackgroundMovedData V₀ B) V₀ = B :=
    funext fun c ↦ layerRows_eq_of_eq_expU_mul
      (((norm_le_pi_norm B c).trans hB).trans_lt hlog) rfl
  have hone {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} (hB : ‖B‖ ≤ Z.radius) (c) :
      ‖((retainedBackgroundMovedData V₀ B c * (V₀ c)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := by
    rw [retainedBackgroundMovedData, mul_inv_cancel_right, expU_val]
    refine norm_exp_sub_one_lt_one ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    exact ((norm_le_pi_norm B c).trans hB).trans_lt hlog
  -- the minimiser at real data has these averages
  have hreal {V₁ : Data G S} {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
      (hB : B ∈ rowPolydisc G (LBond D.toSeqDom) Z.radius)
      (h₁ : V₁.toLayer D = retainedBackgroundMovedData V₀ B) :
      ∃ U : SupportField G W, U ∈ constraintSet hr D W hG a₀v V₁ ∧
        ∀ b (hb : b ∈ bondsIn W), (U ⟨b, hb⟩ : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
          D.complexAxialMinimiser hG W Z.data Z.field Z.radius Z.bound
            (retainedBackgroundMovedData V₀ B) b.1 b.2 := by
    obtain ⟨U, hU, hUe, -⟩ := hbase.exists_isMinimal_complexAxialMinimiser (V := V₁) hr hRM ha₀
      hac.2.1 hW (by rwa [← layerRows_toLayer, h₁, hrows hB.2]) (by rw [h₁]; exact hone hB.2)
    exact ⟨U, hU.1, h₁ ▸ hUe⟩
  have hbase₀ : retainedBackgroundMovedData V₀ 0 = V₀ := by
    funext c
    simp [retainedBackgroundMovedData]
  have hU₀ : restrict W Z.field ∈ regularFields D W hG a₀v := by
    obtain ⟨U, hU, hUe⟩ := hreal (zero_mem_rowPolydisc hρ₀) hbase₀.symm
    rw [hbase₀, complexAxialMinimiser_base hbase] at hUe
    convert hU.1
    funext c
    exact Subtype.ext (hUe c c.2).symm
  have hdefB {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
      (hB : B ∈ rowPolydiscC G (LBond D.toSeqDom) Z.radius) :
      D.IsComplexAxialMinimiserDefined hG W a₀v Z.data Z.field Z.radius Z.bound
          (retainedBackgroundMovedData V₀ B) ∧
        S.IsAverageDefined i hi (D.complexAxialMinimiser hG W Z.data Z.field Z.radius Z.bound
          (retainedBackgroundMovedData V₀ B)) b := by
    have hr' := hrows hB.2
    have hle := mul_le_mul_of_nonneg_left hB.2 hB₆
    exact ⟨hmin rfl D hRM W hW _ _ _ _ _ hbase a₀v ha₀ hac.1.2.2 hU₀ _ (hone hB.2)
      (by rwa [hr']) (by rw [hr']; exact hle.trans hBρ.1.2.2),
      (hdef rfl hmT D hRM W hW _ _ _ _ _ hbase a₀v ha₀ hac.1.1 hU₀ _ (by rwa [hr'])
        (by rw [hr']; exact hle.trans hBρ.1.1) i hi b hbΩ hbW).1⟩
  have hmoved (B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) (c) :
      AnalyticAt ℂ (fun B ↦ (retainedBackgroundMovedData V₀ B c : Matrix (Fin N) (Fin N) ℂ)) B := by
    simp only [retainedBackgroundMovedData, Units.val_mul]
    exact AnalyticAt.fun_mul ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp_of_eq
      (AnalyticAt.fun_const_smul (c := Complex.I) (analyticAt_pi_iff.1 analyticAt_id c)) rfl)
        analyticAt_const
  have hΩ : D.Ω 1 ⊆ W := fun x hx ↦ hW x x hx (by rw [Blocks.dinf_self]; exact Nat.zero_le _)
  have key : Set.EqOn
      (fun B ↦ (S.complexAverage i hi (D.complexAxialMinimiser hG W Z.data Z.field Z.radius Z.bound
        (retainedBackgroundMovedData V₀ B)) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ))
      (fun B ↦ (retainedBackgroundMovedData V₀ B (D.toLBond hi b hb) : Matrix (Fin N) (Fin N) ℂ))
      (rowPolydiscC G (LBond D.toSeqDom) Z.radius) := by
    refine eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG (fun B hB ↦ ?_)
      (fun B _ ↦ hmoved B _) fun B hB ↦ ?_
    · exact Scales.IsAverageDefined.analyticAt (hdefB hB).2 fun c hc ↦
        (hdefB hB).1.analyticAt hΩ (hmoved B) (bondsIn_mono hbW hc)
    obtain ⟨B', hB'⟩ := exists_lieRows_eq (D := D) (hG := hG) hB.1
    have h₁ : (Data.expMul hG B' Z.data).toLayer D = retainedBackgroundMovedData V₀ B := by
      rw [toLayer_expMul, hB']
    obtain ⟨U, hU, hUe⟩ := hreal hB h₁
    have h2 := hU.2 i hi b hb (hbW hbc) (hbW hbc')
    have h3 := havg rfl D hRM hG ha₀ hac.1.2.1 hU.1 (F := U.extend 1)
      (by funext c; exact extend_of_mem _ _ c.2) (Data.expMul hG B' Z.data).background hi b hbΩ hbW
    have h4 : S.complexAverage i hi (U.extend 1).toConfig b.1 b.2 =
        S.complexAverage i hi (D.complexAxialMinimiser hG W Z.data Z.field Z.radius Z.bound
          (retainedBackgroundMovedData V₀ B)) b.1 b.2 := by
      refine Scales.complexAverage_congr fun c hc ↦ ?_
      rw [← hUe c (bondsIn_mono hbW hc), GField.toConfig_apply, extend_of_mem _ _
        (bondsIn_mono hbW hc)]
    refine congrArg Units.val (h4.symm.trans (h3.symm.trans ?_))
    rw [h2, ← h₁, Data.toLayer_toLBond]
  have hVrow : V' = retainedBackgroundMovedData V₀ (WilsonLoop.layerRows V' V₀) :=
    funext fun c ↦ (expU_I_smul_layerRows_mul (hV.norm_mul_inv_sub_one_lt c)).symm
  have h := key hV.layerRows_mem
  rw [Scales.complexAverages_of_le _ hi, minimiserAt, ← hV', hVrow]
  refine Units.ext (h.trans (congrArg Units.val ?_))
  refine (congrFun hVrow.symm _).trans ?_
  rw [hV', ComplexData.toLayer_toLBond,
    ComplexData.piecewise_apply_of_mem hi (Scales.mem_bondsWithin.2 ⟨hbW hbc, hbW hbc'⟩)]

end CoreLean.WilsonLoop.DomainSeq
