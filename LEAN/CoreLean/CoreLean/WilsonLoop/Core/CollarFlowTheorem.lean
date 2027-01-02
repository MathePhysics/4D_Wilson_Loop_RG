module

public import CoreLean.WilsonLoop.Core.CollarFlowBase
public import CoreLean.WilsonLoop.Core.FlowClosenessBounds
public import CoreLean.WilsonLoop.Core.FlowHolomorphic
public import CoreLean.WilsonLoop.Core.FlowReal
public import CoreLean.WilsonLoop.Core.LocalReference

/-!
# The minimiser along a change of the data

The proof of `lem:collar-flow` from its parts.  The field `𝔶` and the transformation `g` are those of the flow in `n`
steps, where the number `n` depends on the setting and the reference field, but not on the argument.  The states of the
flow satisfy the bounds of (i) after every step; the bounds of (ii), the values in `G` and `𝔤`, and the holomorphy are
proved for the same steps.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_hasCollarFlow`: the lemma for a refinement.
* `CoreLean.WilsonLoop.exists_collarFlow`: `lem:collar-flow`.

## References

* Core `lem:collar-flow`; the remark after (G2).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SequenceAverages SequenceIndex

namespace LocalisedSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
  {he' : e' ≤ S.mT} {R R' : ℕ} {r : ℝ}

/-- The function `κ` of the derivative of the minimiser serves for every smaller bound of the data. -/
theorem IsGaugeFunction.mono [NeZero R'] {L : ℕ} {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput}
    {C : BaseConstants N L} {ν : FlowNumbers} {he₁ : C.P.size.m₁ ≤ e'} {ϑ ϑ' Cm : ℝ} {U : SupportField G 𝔖.X}
    {Z : MinimiserCentre G S} {𝔨 : ComplexData N S → (Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) → Form1 N S.size →
      Site S.size → Matrix (Fin N) (Fin N) ℂ}
    (h : 𝔖.IsGaugeFunction hG C ν he₁ ϑ Cm U Z 𝔨) (hϑ : ϑ' ≤ ϑ) : 𝔖.IsGaugeFunction hG C ν he₁ ϑ' Cm U Z 𝔨 where
  derivative hτ hτϑ _ hV := h.derivative hτ (hτϑ.trans hϑ) fun i hi ↦ (hV i hi).mono subset_rfl hϑ
  analyticAt hV := h.analyticAt fun i hi ↦ (hV i hi).mono subset_rfl hϑ
  mem_lie hV := h.mem_lie fun i hi ↦ (hV i hi).mono subset_rfl hϑ

omit [CompactSpace G.carrier] in
/-- An argument of the lemma for a bound is one for every larger bound. -/
theorem IsFlowArgument.mono [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {ν : FlowNumbers}
    {ϑ ϑ' τ₀ : ℝ} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {I : FlowArgument N S}
    (h : 𝔖.IsFlowArgument hG ν ϑ U Z τ₀ I) (hϑ : ϑ ≤ ϑ') : 𝔖.IsFlowArgument hG ν ϑ' U Z τ₀ I where
  isFlowBase := h.isFlowBase
  isFlowSource := ⟨h.isFlowSource.move_mem, h.isFlowSource.exponent_mem, h.isFlowSource.exponent_eq_zero,
    fun x hx ↦ (h.isFlowSource.norm_le x hx).trans hϑ⟩
  le := h.le.trans hϑ
  norm_le b hb := (h.norm_le b hb).trans hϑ

omit [NeZero N] [CompactSpace G.carrier] in
/-- The constant of a reference field is not negative, if the support is not empty. -/
theorem _root_.CoreLean.WilsonLoop.IsReferenceField.nonneg {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {t : ℝ}
    {U : SupportField G 𝔖.X} (h : IsReferenceField 𝔖 hG t U) {x : Site S.size} (hx : x ∈ 𝔖.Y) : 0 ≤ t := by
  obtain ⟨_, _, r₀, r₁, r₂, hr, -⟩ := h.unitGauge x hx
  exact (add_nonneg (add_nonneg r₀.2 r₁.2) r₂.2).trans hr

omit [CompactSpace G.carrier] in
/-- The constant `t` of the reference field enters the conclusion at the sites of the support only. -/
theorem IsCollarFlow.congr_constant [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {ν : FlowNumbers}
    {Cfl cg : ℝ} {Cβ : ℝ → ℝ} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {t t' τ₀ : ℝ} {I : FlowArgument N S}
    {y : Form1 N S.size} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I y g) (ht : ∀ x ∈ 𝔖.Y, t = t') :
    𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t' τ₀ I y g :=
  { h with current_le := fun s hs x hx ↦ ht x hx ▸ h.current_le s hs x hx }

/-- **`lem:collar-flow` for a refinement** (Core).  The rate `ν.rate` is at most a number which depends on `L` and `G`
only, and the block size `L^{e'}` of the localised sequence is at least a number which depends on `L`, `G`, and the
numbers `ν`. -/
theorem exists_hasCollarFlow [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L)
    (hodd : Odd L) {βd : ℝ} (hβ : 0 < βd) (hβ₁ : βd < 1) :
    ∃ δ₀ > 0, ∃ n₁ : ℕ, ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      ∀ {Kd : BackgroundFieldNumbers}, HasSupportMovedMinimiser K hr hG Kd → n₁ ≤ K.eM₁ →
      ∀ {ν : FlowNumbers}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 < ν.radius → 0 ≤ ν.bound → ν.βd = βd →
        0 < ν.rate → ν.rate ≤ δ₀ →
    ∃ ϑ Cfl cg Cb ϱ : ℝ, 0 < ϑ ∧ 0 ≤ Cfl ∧ (0 ≤ cg ∧ 0 ≤ Cb) ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), S.L = L → e' ≤ e → 27 ≤ R → 27 ≤ R' → ϱ ≤ (S.L : ℝ) ^ e' →
      ∀ {M₁ m₀ : ℕ} {gd : CubeGrid S.size} {Y₀ : Finset (Site S.size)}, m₀ ≤ S.k → 𝔖.IsRefinement M₁ m₀ gd Y₀ →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
        𝔖.HasCollarFlow hr hG ν ϑ Cfl cg fun _ ↦ Cb := by
  obtain ⟨C, hops⟩ := LocalisedSetting.exists_operators (N := N) (G := G) hG hL hodd (β := (1 + βd) / 2)
    (by linarith only [hβ]) (by linarith only [hβ₁])
  obtain ⟨nG, hgauge⟩ := exists_isGaugeFunction (N := N) hr hG hL hodd C
  obtain ⟨δF, hδF, nF, hflow⟩ := exists_isFlowState_flowGauge (N := N) (hr := hr) (hG := hG) hL hodd C hβ hβ₁
  obtain ⟨δB, hδB, nB, hclose⟩ := exists_flow_closeness_bounds (N := N) hr hG hL hodd C hβ hβ₁
  refine ⟨min δF δB, lt_min hδF hδB, max (max nG C.P.size.m₁) (max nF nB), ?_⟩
  intro K hK Kd hS hn₁ ν hν₀ hν₁ hνr hνb hνβ hδ hδ'
  simp only [max_le_iff] at hn₁
  obtain ⟨⟨hnG, hm₁⟩, hnF, hnB⟩ := hn₁
  subst hνβ
  obtain ⟨ϑG, Cm, hϑG, hCm, hgauge⟩ := hgauge hK hS hnG hν₀ hν₁ hνr hνb
  obtain ⟨ϑk, hϑk⟩ : ∃ ϑk : ℝ, ϑk = min ϑG C.ϑ := ⟨_, rfl⟩
  have hϑk₀ : 0 < ϑk := by rw [hϑk]; exact lt_min hϑG C.ϑ_pos
  have hkG : ϑk ≤ ϑG := hϑk ▸ min_le_left _ _
  have hkC : ϑk ≤ C.ϑ := hϑk ▸ min_le_right _ _
  obtain ⟨ϑF, Cy, cg, ϱF, hϑF, hFk, hCy, hcg, hflow⟩ :=
    hflow hK hS hnF hν₀ hν₁ hνr hνb rfl hδ (hδ'.trans (min_le_left _ _)) hϑk₀ hCm
  obtain ⟨ϑB, Cb, ϱB, hϑB, hCb, hclose⟩ :=
    hclose hK hS hnB hν₀ hν₁ hνr hνb rfl hδ (hδ'.trans (min_le_right _ _)) hϑk₀ hCm hCy hcg
  obtain ⟨ϑA, ϱA, hϑA, hana⟩ :=
    exists_analyticAt_flowGauge (N := N) hr hG hL C hK hS hν₀ hν₁ hνr hνb hδ.le hβ₁ hϑk₀ hCy hcg
  obtain ⟨ϑM, ϱM, hϑM, hreal⟩ :=
    exists_flowGauge_mem (N := N) hr hG hL C hK hS hν₀ hν₁ hνr hνb hδ.le hβ₁ hϑk₀ hCy hcg
  obtain ⟨ϑO, ϱO, hϑO, hone⟩ :=
    exists_flowGauge_eq_one (N := N) hr hG hL C hK hS hν₀ hν₁ hνr hνb hδ.le hβ₁ hϑk₀ hCy hcg
  obtain ⟨ϑI, Cfl, ϱI, hϑI, hCfl, hcol⟩ :=
    exists_isCollarFlow_of_isFlowState (N := N) hr hG hL hK hS hν₀ hν₁ hνr hνb hδ.le hβ₁ hCy hcg
  -- the numbers
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (min ϑF ϑB) (min (min ϑA ϑM) (min ϑO ϑI)) := ⟨_, rfl⟩
  have hϑ₀ : 0 < ϑ := by rw [hϑ]; positivity
  have hϑl := hϑ.le
  simp only [le_min_iff] at hϑl
  obtain ⟨⟨tF, tB⟩, ⟨tA, tM⟩, tO, tI⟩ := hϑl
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = L * K.R₂ * K.M₁ + ((20 + 5 * C.P.size.R_sf) * L ^ C.P.size.m₁ + 5) +
    10 * L ^ C.P.size.m₁ + L ^ C.P.size.m₁ + 1 := ⟨_, rfl⟩
  refine ⟨ϑ, Cfl, cg, Cb, max (max (max ϱF ϱB) (max ϱA ϱM)) (max (max ϱO ϱI) (max C.ϱ q)), hϑ₀, hCfl, ⟨hcg, hCb⟩, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hee' hR hR' hϱ M₁ m₀ gd Y₀ hm₀ hr' heM₁ hsupp t₀ ht₀ϑ U hU₀ Z hZ
  obtain rfl := hSL
  simp only [max_le_iff] at hϱ
  obtain ⟨⟨⟨rF, rB⟩, rA, rM⟩, ⟨rO, rI⟩, rC, rq⟩ := hϱ
  have hqN : q ≤ S.L ^ e' := by exact_mod_cast rq
  rw [hq] at hqN
  have hsize : S.L * K.R₂ * K.M₁ ≤ S.L ^ e' := by omega
  have hwd : (20 + 5 * C.P.size.R_sf) * S.L ^ C.P.size.m₁ + 5 ≤ S.L ^ e' := by omega
  have h10 : 10 * S.L ^ C.P.size.m₁ < S.L ^ S.mT := by
    have h₁ : S.L ^ e' ≤ S.L ^ S.mT := Nat.pow_le_pow_right S.L_pos he'
    omega
  have hL₁ : 1 < S.L := by omega
  have he₁ : C.P.size.m₁ ≤ e' := (Nat.pow_le_pow_iff_right hL₁).1 (by omega)
  have hLe' : S.L ≤ S.L ^ e' := by
    refine le_trans ?_ hsize
    have h₁ : 0 < K.R₂ * K.M₁ := Nat.mul_pos (by have := K.twentyOne_mul_le_R₂; have := K.M₁_pos; omega)
      K.M₁_pos
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ h₁
  have hRM₁ : S.L ≤ R * S.L ^ e :=
    (hLe'.trans (Nat.pow_le_pow_right S.L_pos hee')).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hX : ∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X := fun x hx z hz ↦
    hr'.mem_X 0 x hx (by rw [𝔖.D.Ω_zero]; exact Finset.mem_univ x) z (by
      rw [pow_zero, mul_one]; exact hz.trans (hL.trans hLe'))
  have hR₂ : 5 < K.R₂ := by have := K.twentyOne_mul_le_R₂; have := K.M₁_pos; omega
  have hCϱ : C.ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) := by
    refine rC.trans ?_
    exact_mod_cast Nat.le_mul_of_pos_left (S.L ^ e') (by omega : 0 < R')
  -- the support in the finer grid of the operators
  have hsupp₁ : 𝔖.IsSupport C.P.size.m₁ (hm₁.trans heM₁) K.R₂ := by
    have h₁ := 𝔖.isSupport_iff.1 hsupp
    refine 𝔖.isSupport_iff.2 ⟨h₁.1.of_dvd ?_, fun x y hy hxy ↦ h₁.2 x y hy (hxy.trans ?_)⟩
    · rw [S.grid_side, S.grid_side]; exact pow_dvd_pow S.L hm₁
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.L_pos hm₁))
  -- the constant of the reference field is not negative
  obtain ⟨t, ht, htϑ, hU, htt⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ ϑ ∧ IsReferenceField 𝔖 hG t U ∧ ∀ x ∈ 𝔖.Y, t = t₀ :=
    ⟨max t₀ 0, le_max_right _ _, max_le ht₀ϑ hϑ₀.le, hU₀.mono (le_max_left _ _),
      fun x hx ↦ max_eq_left (hU₀.nonneg hx)⟩
  have hopsU : ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ ϑk → ∀ {A : Form1 N S.size} {W : Config N S.size},
      IsBaseRep 𝔖 hG ν.βd τ (U.extend 1).toConfig A W →
      HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
        ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
        ((𝔖.cutForm A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
        ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
        (3 * τ) ((1 + ν.βd) / 2) τ := fun hτ hτk _ _ hW ↦
    hops 𝔖 rfl he₁ hR₂ hsupp₁ hr'.mem_X hwd h10 hCϱ ht ((htϑ.trans tF).trans (hFk.trans hkC)) hτ (hτk.trans hkC) hU hW
  obtain ⟨𝔨, h𝔨⟩ := hgauge 𝔖 rfl hR' hsize he₁ hsupp hr'.mem_X ht ((htϑ.trans tF).trans (hFk.trans hkG)) hU hZ
  replace h𝔨 := h𝔨.mono hkG
  -- the number of the steps
  obtain ⟨nS, hnS, hst⟩ := hflow 𝔖 rfl hee' hR hR' hsize rF he₁ hm₀ hr' hsupp ht (htϑ.trans tF) hU hopsU hZ h𝔨
  obtain ⟨nC, hnC, hcl⟩ := hclose 𝔖 rfl hee' hR hR' hsize rB he₁ hm₀ hr' hsupp ht (htϑ.trans tB) hU hopsU hZ h𝔨
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = max nS nC := ⟨_, rfl⟩
  have hn₀ : 0 < n := hnS.trans_le (hn ▸ le_max_left _ _)
  have hnn : (n : ℝ) / n = 1 := div_self (by exact_mod_cast hn₀.ne')
  have hstate {τ₀ : ℝ} {I : FlowArgument N S} (hI : 𝔖.IsFlowArgument hG ν ϑ U Z τ₀ I) :=
    hst n (hn ▸ le_max_left _ _) (hI.mono tF)
  refine ⟨fun I ↦ logForm I.config (𝔖.flowConfig hG Z I ((1 : ℝ) : ℂ)
    (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n n)),
    fun I ↦ 𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n n, fun τ₀ I hI ↦ ?_, ?_, ?_⟩
  · have hone' := hone 𝔖 rfl hR' hsize rO hRM₁ hX he₁ hsupp ht (htϑ.trans tO) hU hopsU hZ h𝔨 hϑ₀.le tO hn₀ hI
      (hstate hI)
    have hlast := hstate hI n le_rfl
    rw [hnn] at hlast
    have hb := hcl n (hn ▸ le_max_right _ _) (hI.mono tB) (hstate hI) hone' (y := logForm I.config (𝔖.flowConfig hG Z I
      ((1 : ℝ) : ℂ) (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n n))) rfl
    exact (hcol 𝔖 rfl hR' hsize rI hRM₁ hX hsupp ht (htϑ.trans tI) hU hZ hϑ₀.le tI hI hlast (hone' n le_rfl) rfl
      (Cβ := fun _ ↦ Cb) (fun β hβ₀ hβd x hx ↦ (hb β hβ₀ hβd x hx).1)
      (fun β hβ₀ hβd x hx m hm ↦ (hb β hβ₀ hβd x hx).2 m hm)).congr_constant htt
  · intro 𝓔 _ _ I p hI hhol
    have h₁ := hana 𝔖 rfl hR' hsize rA hRM₁ hX he₁ hsupp ht (htϑ.trans tA) hU hopsU hZ h𝔨 hϑ₀.le tA hn₀ (I := I) (p := p)
      (hI.mono fun q hq ↦ ⟨hq, fun k hk ↦ by obtain ⟨τ₀, hq⟩ := hq; exact hstate hq k hk⟩) hhol n le_rfl
    rw [hnn] at h₁
    exact ⟨h₁.2, h₁.1⟩
  · intro τ₀ I hI hc hg hm he
    have h₁ := hreal 𝔖 rfl hR' hsize rM hRM₁ hX he₁ hsupp ht (htϑ.trans tM) hU hopsU hZ h𝔨 hϑ₀.le tM hn₀ hI (hstate hI)
      hc hg hm he n le_rfl
    rw [hnn] at h₁
    exact h₁

end LocalisedSetting

/-- **The minimiser along a change of the data** (Core, `lem:collar-flow`).  For the numbers `K` of `thm:minimiser` with a
block size `M₁` of the support which is at least a number depending on `L` and `G`, and for numbers `ν` whose rate is at most
such a number, the lemma holds for every sufficiently large block size `M_c = L^{eMc}` of the localised sequences. -/
theorem exists_collarFlow {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (hodd : Odd L) {βd : ℝ} (hβ : 0 < βd) (hβ₁ : βd < 1) :
    ∃ δ₀ > 0, ∃ n₁ : ℕ, ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      ∀ {Kd : BackgroundFieldNumbers}, HasSupportMovedMinimiser K hr hG Kd → n₁ ≤ K.eM₁ →
      ∀ {ν : FlowNumbers}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 < ν.radius → 0 ≤ ν.bound → ν.βd = βd →
        0 < ν.rate → ν.rate ≤ δ₀ → ∃ e₀ : ℕ, ∀ eMc, e₀ ≤ eMc →
          ∃ (ϑ Cfl cg : ℝ) (Cβ : ℝ → ℝ), 0 ≤ cg ∧ (∀ β, 0 ≤ Cβ β) ∧ K.IsCollarFlowConstants hr hG eMc ν ϑ Cfl cg Cβ := by
  obtain ⟨δ₀, hδ₀, n₁, H⟩ := LocalisedSetting.exists_hasCollarFlow (N := N) hr hG hL hodd hβ hβ₁
  refine ⟨δ₀, hδ₀, n₁, ?_⟩
  intro K hK Kd hS hn₁ ν hν₀ hν₁ hνr hνb hνβ hδ hδ'
  obtain ⟨ϑ, Cfl, cg, Cb, ϱ, hϑ, hCfl, ⟨hcg, hCb⟩, H⟩ := H hK hS hn₁ hν₀ hν₁ hνr hνb hνβ hδ hδ'
  have hL₁ : 1 < L := by omega
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℕ, max ϱ ((K.R₂ * L ^ K.eM₁ : ℕ) : ℝ) ≤ (L : ℝ) ^ e₀ :=
    (pow_unbounded_of_one_lt (max ϱ ((K.R₂ * L ^ K.eM₁ : ℕ) : ℝ)) (by exact_mod_cast hL₁ : (1 : ℝ) < L)).imp
      fun _ h ↦ h.le
  refine ⟨e₀, fun eMc heMc₀ ↦ ⟨ϑ, Cfl, cg, fun _ ↦ Cb, hcg, fun _ ↦ hCb, hϑ, hCfl, ?_, ?_⟩⟩
  all_goals have hbig := he₀.trans (pow_le_pow_right₀ (by exact_mod_cast hL₁.le : (1 : ℝ) ≤ L) heMc₀)
  all_goals have hϱ : ϱ ≤ (L : ℝ) ^ eMc := (le_max_left _ _).trans hbig
  all_goals have hR₂ : K.R₂ * L ^ K.eM₁ ≤ L ^ eMc := by exact_mod_cast (le_max_right _ _).trans hbig
  · intro S hSL e R he D heMc heMc_le hR n hn hn1 hD eg heg heg' hg Y hY
    subst hSL
    have : NeZero R := ⟨by omega⟩
    have hYu : (S.grid (eg + n) heg).IsUnion Y := by
      obtain ⟨T, -, rfl⟩ := CubeGrid.mem_nonemptyUnions.1 hY
      exact (S.grid (eg + n) heg).isUnion_unionSites T
    have hR₂₀ : 0 < K.R₂ := by have := K.twentyOne_mul_le_R₂; have := K.M₁_pos; omega
    have heM : K.eM₁ ≤ eMc :=
      (Nat.pow_le_pow_iff_right hL₁).1 ((Nat.le_mul_of_pos_left _ hR₂₀).trans hR₂)
    have heM₁ : K.eM₁ ≤ S.mT + S.k := by omega
    have hsupp := DomainSeq.isSupport_localisedSetting (D := D) (eMc := eMc) (M₁ := K.M₁) (Y := Y) (heMc := heMc)
      (heMc_le := heMc_le) (hR := hR) (n := n) (hn := hn) (hD := hD) (g := S.grid (eg + n) heg) (hg := hg) (heM₁ := heM₁)
      (R₂ := K.R₂) (hYu.of_dvd (by rw [S.grid_side, S.grid_side]; exact pow_dvd_pow S.L (by omega)))
      (hg' := by omega) (fun _ ↦ hYu.of_dvd (by rw [S.grid_side, S.grid_side]; exact pow_dvd_pow S.L (by omega)))
      K.M₁_pos hR₂
    have href := DomainSeq.isRefinement_localisedSetting (D := D) (eMc := eMc) (M₁ := K.M₁) (Y := Y) (heMc := heMc)
      (heMc_le := heMc_le) (hR := hR) (n := n) (hn := hn) (hD := hD) (g := S.grid (eg + n) heg) (hg := hg) hY
      (by rw [S.grid_side, ← pow_add]; exact Nat.pow_le_pow_right S.L_pos (by omega))
    exact H _ rfl heMc_le hR le_rfl hϱ hn href hsupp
  · intro S hSL e R he heMc 𝔖 heMc_le hR n hn hn1 eM heM heM' Y₀ href hsupp
    subst hSL
    have : NeZero R := ⟨by omega⟩
    obtain ⟨heM₁, hsupp⟩ := hsupp
    exact H 𝔖 rfl heMc_le hR le_rfl hϱ hn href hsupp

end CoreLean.WilsonLoop

end

end
