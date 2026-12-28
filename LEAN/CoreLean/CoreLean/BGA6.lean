module

public import CoreLean.GD14
public import CoreLean.WalkSupport
public import CoreLean.BGA5

@[expose] public section

/-! # `lem:background-admissible`, BGA6: the background is regular on the wide class

The step "the wide class" of the proof of `lem:background-admissible`: a cube `C` of the wide class of the index `j` of
the walk sequence (the old sequence with the block size `M_w`), `10M_wa_j ≤ s_C ≤ 20LM_wa_j`, whose points are regular sites
for the Dirichlet domain, has its neighbourhood of the size `21L` boxes in `Ω_{j-1}` (`retained_base_cover_region`) and in
the support of the step (`IsWalkSupport`), where the plaquettes and the current of a regular
field are bounded at the index `j - 1` (`retained_base_cover_field_bounds`). On the box refined to the grid of the side
`L^{m₁ + j}` of `prop:landau-variants` (`fineSites_refine`) the gauge of that proposition gives `U^{u^{-1}} = e^{ia₀A}`
with the bounds of `eq:regular` to the first order, the constant `B₂L³α` (`retained_base_cover_log_bounds`).
* `regWide_background`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal LatticePaths PairConcrete RetainedUnit RetainedGauge
  SFBounds Blocks

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The background is regular on the wide class of the walk sequence**, with the bounds of the second order (see the
module documentation). -/
theorem regWide_background_two (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ (c₅ B₂ : ℝ) (m₁ : ℕ), 0 < c₅ ∧ 0 ≤ B₂ ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L →
    ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw), m₁ ≤ mw →
      6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
      6 * (S.L : ℝ) * (21 * S.L : ℕ) * (S.L : ℝ) ^ mw ≤
        (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ) →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))) [Fact (S.IsWide ΩD)] (W : Set (Site (SequenceAverages.N0 S))),
      IsWalkSupport S n mw RW ΩD W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → (∀ μ x, U μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG W U α →
      20 * (S.L : ℝ) * (S.L : ℝ) ^ mw * ((S.L : ℝ) ^ 3 * α) ≤ c₅ →
      (walkSeq S n mw hmw hC).toDomSeq.RegWide G (walkSeq S n mw hmw hC).mM U (B₂ * ((S.L : ℝ) ^ 3 * α))
        (dirichletRegularSites (walkSeq S n mw hmw hC) ΩD) true := by
  obtain ⟨mMin, hBox⟩ := retained_landau_box_at_least R₀ G hG hGc hconn
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  have hMargin : 2 ≤ 21 * R₀.L * R₀.L ^ mMin := by
    have := pow_pos R₀.Lpos mMin
    nlinarith
  obtain ⟨c₅, B₂, hc₅, hB₂, hGauge⟩ := hBox mMin (21 * R₀.L) le_rfl le_rfl hL3 R₀.L_odd hMargin
  refine ⟨c₅, B₂, mMin, hc₅, hB₂, ?_⟩
  intro S n hSL mw RW hmw hC hm₁ h126 hRM ΩD hWD W hW U α hα hUG hreg hbud
  set T := walkSeq S n mw hmw hC with hTdef
  have hField := baseFieldBounds_walkSeq hG S n mw hmw hC hreg
  have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  intro j hj c s hc hReg
  -- the cover box on the grid of the walk sequence, and on the grid of the gauge
  obtain ⟨B, M', hRect, hSide, hmj⟩ := retained_base_cover_grid (S := T) c hc
  have hpo : Odd (S.L ^ (mw - mMin)) := S.L_odd.pow
  have hwo : Odd (S.L ^ (mMin + j)) := S.L_odd.pow
  set B' := B.refine (S.L ^ (mw - mMin)) hpo.pos with hB'def
  have hwidth : S.L ^ (mMin + j) * S.L ^ (mw - mMin) = S.L ^ (mw + j) := by
    rw [← pow_add]; congr 1; omega
  have hsites : ∀ margin, B'.fineSites (S.L ^ (mMin + j)) margin = B.fineSites (S.L ^ (mw + j)) margin :=
    fun margin => by rw [hB'def, fineSites_refine B hwo hpo margin, hwidth]
  have hcells : ∀ μ, B'.cells μ * R₀.L ^ mMin = M' := fun μ => by
    rw [← hSide μ, hB'def, ← hSL]
    show B.cells μ * S.L ^ (mw - mMin) * S.L ^ mMin = B.cells μ * T.L ^ T.mM
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm₁]; rfl
  -- the region of the enlarged box
  have hZ : RetainedBaseNeighbourhood T T.mM (21 * S.L) ΩD Set.univ := fun _ _ _ _ _ _ _ _ => Set.mem_univ _
  have hΩ : T.Ω 1 ⊆ ΩD := by
    change (oldSeq S n).Ω 1 ⊆ ΩD
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [oldSeq_Ω_gt S one_pos]; exact Set.empty_subset _
    · rw [oldSeq_Ω_le S hn]
      rcases hWD.out with rfl | hwide
      · exact Set.subset_univ _
      · exact fun x hx => hwide x ⟨x, hx, (le_of_eq (dist_self (α := Tor (ellT S.L S.mT)) x)).trans (mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos 1).le)⟩
  have hRegE := retained_base_cover_region (S := T) (R₁ := 21 * S.L) hj le_rfl hRM ΩD hΩ Set.univ hZ hc hRect hReg
  set Pe := B'.fineSites (S.L ^ (mMin + j)) (21 * S.L * S.L ^ (mMin + j)) with hPedef
  have hPe : ∀ x ∈ Pe, reduceCover (SequenceAverages.N0 T) x ∈ W ∩ T.toDomSeq.Ω (j - 1) := fun x hx => by
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy, hxy⟩ := fineSites_close B' hx
      rw [hsites, show B.fineSites (S.L ^ (mw + j)) 0 = Blocks.Box c s from hRect] at hy
      have hyΩ : S.ef (Blocks.proj y) ∈ T.Ω j := (hc.2.2.2.2.1 y hy).1
      -- the margin of the box is at most `M_wa_j`
      have hM21 : 21 * S.L * S.L ^ mMin ≤ S.L ^ mw :=
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by have := S.Lpos; omega))).trans h126
      have hd : dist (S.ef (Blocks.proj x)) (S.ef (Blocks.proj y)) ≤ ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k j := by
        refine (retained_base_cover_dist (S := S) x y).trans ?_
        have h1 : (Blocks.supZ x y : ℝ) ≤ ((S.L ^ mw : ℕ) : ℝ) * (S.L : ℝ) ^ j := by
          have h2 : Blocks.supZ x y ≤ S.L ^ mw * S.L ^ j :=
            hxy.trans (by rw [pow_add, ← mul_assoc]; exact Nat.mul_le_mul_right _ hM21)
          exact_mod_cast h2
        refine (mul_le_mul_of_nonneg_right h1 (Lattices.sp_pos S.Lpos _).le).trans (le_of_eq ?_)
        simp only [sp, pow_zero, one_mul]; ring
      have hRW : (0 : ℝ) ≤ RW := Nat.cast_nonneg _
      have hsM : ∀ i, (0 : ℝ) ≤ ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k i := fun i =>
        mul_nonneg (Nat.cast_nonneg _) (Lattices.sp_pos S.Lpos _).le
      have hlayer : ∀ i, 1 ≤ i → ∀ v ∈ T.Ω i,
          dist (S.ef (Blocks.proj x)) v ≤ 21 * (((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k i) → Blocks.proj x ∈ W := by
        intro i hi v hv hxv
        have hin : i ≤ n := by
          by_contra h
          change v ∈ (oldSeq S n).Ω i at hv
          rw [oldSeq_Ω_gt S (by omega)] at hv
          exact hv
        change v ∈ (oldSeq S n).Ω i at hv
        rw [oldSeq_Ω_le S hin] at hv
        exact hW.near_layer i hi hin _ v hv (hxv.trans (mul_le_mul_of_nonneg_right (by linarith only [hRW]) (hsM i)))
      rcases Nat.eq_zero_or_pos j with rfl | hjPos
      · obtain ⟨i, hi, z, hz, ⟨v, hv, hzv⟩, hyz⟩ := hReg y hy
        have hyz' : @dist (Tor (ellT S.L S.mT)) _ (S.ef (Blocks.proj y)) z ≤ 20 * (((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k i) := hyz
        rcases Nat.eq_zero_or_pos i with rfl | hiPos
        · refine hW.near_domain _ v hv ?_
          have h1n : 4 ≤ S.L ^ mw := ((by norm_num : 4 ≤ 6 * 1 * (21 * 1) * 1).trans (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul le_rfl S.Lpos) (Nat.mul_le_mul le_rfl S.Lpos)) (pow_pos S.Lpos mMin))).trans h126
          have h1 : (4 : ℝ) ≤ ((S.L ^ mw : ℕ) : ℝ) := by exact_mod_cast h1n
          have h2 := mul_le_mul_of_nonneg_right h1 (Lattices.sp_pos S.Lpos (k := S.k) 0).le
          have hzv' : @dist (Tor (ellT S.L S.mT)) _ z v ≤ 4 * sp S.L S.k 0 := hzv
          have h3 := mul_nonneg hRW (hsM 0)
          have t1 : @dist (Tor (ellT S.L S.mT)) _ (S.ef (Blocks.proj x)) v ≤ @dist (Tor (ellT S.L S.mT)) _ (S.ef (Blocks.proj x)) (S.ef (Blocks.proj y)) +
              @dist (Tor (ellT S.L S.mT)) _ (S.ef (Blocks.proj y)) v := dist_triangle _ _ _
          have t2 : @dist (Tor (ellT S.L S.mT)) _ (S.ef (Blocks.proj y)) v ≤ @dist (Tor (ellT S.L S.mT)) _ (S.ef (Blocks.proj y)) z + @dist (Tor (ellT S.L S.mT)) _ z v :=
            dist_triangle _ _ _
          change @dist (Tor (ellT S.L S.mT)) _ (S.ef (Blocks.proj x)) v ≤ _
          linarith only [h2, h3, hd, hyz', hzv', t1, t2, hsM 0]
        · refine hlayer i hiPos z hz.1.1 ?_
          have h1 : sp S.L S.k 0 ≤ sp S.L S.k i :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.zero_le i)) (eta_pos S.Lpos).le
          have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (S.L ^ mw))
          linarith only [h2, hd, hyz', dist_triangle (S.ef (Blocks.proj x)) (S.ef (Blocks.proj y)) z]
      · exact hlayer j hjPos _ hyΩ (hd.trans (le_mul_of_one_le_left (hsM j) (by norm_num)))
    · rw [hPedef, hsites] at hx
      refine (hRegE x (B.fineSites_mono_margin _ ?_ hx)).2
      have : S.L ^ (mMin + j) ≤ S.L ^ (mw + j) := Nat.pow_le_pow_right S.Lpos (by omega)
      exact Nat.mul_le_mul_left _ this
  have hLocal := retained_base_cover_field_bounds (S := T) hG hα hField (hj.trans le_rfl) hPe
  -- the side of the box and the budget
  have hM' : (M' : ℝ) * (S.L : ℝ) ^ j = s := by exact_mod_cast hmj
  have hUpper : (s : ℝ) ≤ 20 * (S.L : ℝ) * (S.L : ℝ) ^ mw * (S.L : ℝ) ^ j := by
    have hh := hc.2.2.2.1
    change s ≤ 20 * S.L * S.L ^ mw * S.L ^ j at hh
    exact_mod_cast hh
  have hSide' : (M' : ℝ) ≤ 20 * (S.L : ℝ) * (S.L : ℝ) ^ mw :=
    le_of_mul_le_mul_right (hM'.trans_le hUpper) (pow_pos hLp _)
  have hBudget : (M' : ℝ) * ((S.L : ℝ) ^ 3 * α) ≤ c₅ :=
    (mul_le_mul_of_nonneg_right hSide' (by positivity)).trans hbud
  -- the gauge of `prop:landau-variants`
  have hGaugeS := hGauge S.k j hj B' M' (fun μ => (hcells μ).le) ⟨0, hcells 0⟩
  rw [← hSL] at hGaugeS
  obtain ⟨u, A, hu, hA, hLink, hA_Bounds⟩ := hGaugeS
    (fun μ z => U μ (reduceCover (SequenceAverages.N0 S) z)) ((S.L : ℝ) ^ 3 * α) (by positivity) hBudget
    (fun μ z _ _ => hUG μ _) hLocal.1 (fun μ x hx hx' hSix => hLocal.2 μ x hx hx' (fun ν hν =>
      ⟨(hSix ν hν).1.swap, (hSix ν hν).2.swap⟩))
  -- the gauge as a regularity of the wide class
  let C := fun μ z => (a0 S : ℂ) • A μ z
  have hBound := retained_base_cover_log_bounds (S := T) (B'.fineSites (S.L ^ (mMin + j)) 0) j _ A hA_Bounds
  have hLe : B₂ * (M' : ℝ) * ((S.L : ℝ) ^ 3 * α) ≤ ((s : ℝ) / (S.L : ℝ) ^ j) * (B₂ * ((S.L : ℝ) ^ 3 * α)) := by
    rw [show (s : ℝ) / (S.L : ℝ) ^ j = M' from (div_eq_iff (pow_pos hLp _).ne').2 hM'.symm]
    exact le_of_eq (by ring)
  have hD : ∀ {z : Blocks.Zp}, z ∈ Blocks.Box c s → z ∈ B'.fineSites (S.L ^ (mMin + j)) 0 := fun {z} hz => by
    rw [hsites]
    change z ∈ B.fineSites (T.L ^ (T.mM + j)) 0
    rw [hRect]
    exact hz
  have hDE : B'.fineSites (S.L ^ (mMin + j)) 0 ⊆ Pe := B'.fineSites_mono_margin _ (Nat.zero_le _)
  refine ⟨fun z => (u z)⁻¹, C, fun z hz => G.carrier.inv_mem (hu z (hDE (hD hz))), ?_, ?_, ?_⟩
  · intro μ z hz hz'
    obtain ⟨hv, _, _⟩ := hBound μ z (hD hz)
    refine ⟨G.smul_mem_lie (hA μ z) (a0 S), ?_, ?_⟩
    · change (u z)⁻¹ * U μ (Blocks.proj (N := SequenceAverages.N0 S) z) * ((u (z + Blocks.DomSeq.ez μ))⁻¹)⁻¹ =
        expU (Complex.I • C μ z)
      rw [inv_inv]
      exact hLink μ z (hDE (hD hz)) (hDE (hD hz'))
    · exact (le_div_iff₀ (pow_pos hLp j)).2 ((mul_comm _ _).le.trans (hv.trans hLe))
  · intro μ ν z hz _ _ _
    have hd := (hBound ν z (hD hz)).2.1 μ
    have hd' := (le_div_iff₀ (pow_pos (pow_pos hLp j) 2)).2 ((mul_comm _ _).le.trans (hd.trans hLe))
    rw [← pow_mul, mul_comm j 2] at hd'
    exact hd'
  · intro _ μ z hz
    have hzz : z ∈ Blocks.Box c s := hz z (by simp [Blocks.supZ])
    have hd := (hBound μ z (hD hzz)).2.2
    have hd' := (le_div_iff₀ (pow_pos (pow_pos hLp j) 3)).2 ((mul_comm _ _).le.trans (hd.trans hLe))
    rw [← pow_mul, mul_comm j 3] at hd'
    exact hd'

/-- `regWide_background_two` with the bounds of the first order only. -/
theorem regWide_background (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ (c₅ B₂ : ℝ) (m₁ : ℕ), 0 < c₅ ∧ 0 ≤ B₂ ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L →
    ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw), m₁ ≤ mw →
      6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
      6 * (S.L : ℝ) * (21 * S.L : ℕ) * (S.L : ℝ) ^ mw ≤
        (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ) →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))) [Fact (S.IsWide ΩD)] (W : Set (Site (SequenceAverages.N0 S))),
      IsWalkSupport S n mw RW ΩD W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → (∀ μ x, U μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG W U α →
      20 * (S.L : ℝ) * (S.L : ℝ) ^ mw * ((S.L : ℝ) ^ 3 * α) ≤ c₅ →
      (walkSeq S n mw hmw hC).toDomSeq.RegWide G (walkSeq S n mw hmw hC).mM U (B₂ * ((S.L : ℝ) ^ 3 * α))
        (dirichletRegularSites (walkSeq S n mw hmw hC) ΩD) := by
  obtain ⟨c₅, B₂, m₁, hc₅, hB₂, H⟩ := regWide_background_two G hG hGc hconn R₀
  refine ⟨c₅, B₂, m₁, hc₅, hB₂, fun S n hSL mw RW hmw hC hm₁ h126 hRM ΩD _ W hW U α hα hUG hreg hbud
    j hj c s hc hR => ?_⟩
  obtain ⟨u, A, h1, h2, h3, -⟩ := H S n hSL mw RW hmw hC hm₁ h126 hRM ΩD W hW U α hα hUG hreg hbud j hj c s hc hR
  exact ⟨u, A, h1, h2, h3, fun h => by cases h⟩

end WalkFamilies
end CoreLean
