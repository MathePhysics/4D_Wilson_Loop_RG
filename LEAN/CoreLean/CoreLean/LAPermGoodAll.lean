module

public import CoreLean.LAPermPair2
public import CoreLean.LAPermAxial
public import CoreLean.LAIIF36

@[expose] public section

/-! # The conditions of goodness at a real pair

BALABAN_CORE.tex, `lem:permuted-grid-maps`. The three conditions on averages which the transport of the potential under a permuted grid
map needs, for a real pair of the space of `Z ⊃ Y^∼`: the critical configuration on `Y^{∼−2}` (`choice_critical_real`), the pair on `Y`
(`bgGood_scale`: the plaquettes of the pair on `Z` are at most `α₀(a₀/a_{n+1})²`, and the sites within `12L^{m_w+n}` of `Y` lie in
`Y^∼ ⊂ Z`), and the averages of the pair on the chains of the minimal sequence of `Y` (`axGood_minimal`).
* `choice_good`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity MultiscaleAverages
  LatticePaths WalkFamilies RetainedSmallField GridMaps RetainedVariational

variable {N : ℕ} [NeZero N]

theorem choice_good (GG : GaugeGroup N) (hG : GG.LieInput) (hGc : IsClosed GG.mats)
    (hconn : IsConnected (GG.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (hh : 1 ≤ h) :
    ∃ cg : ℝ, 0 < cg ∧ ∀ (G : WGrid) (_ : hS G.S = h) (Q : PairSetting hG G.S), G.S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → ∀ (hmc : Q.mc ≤ G.S.mM) (hRS : 27 ≤ G.S.R),
      2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM → G.S.Ω (G.n + 2) = ∅ → 2 ≤ Q.P.R₂ →
      G.S.L * Q.P.R₂ * G.S.L ^ Q.P.m₁ ≤ G.S.L ^ Q.mc →
    ∀ (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (Y : Finset (Tor (ellT G.T.L G.T.mT))),
      Y ⊆ (lat_piSide_finite (S := G.T) hmn).toFinset →
    ∀ {Z : Set (Tor (ellT G.S.L G.S.mT))} (_ : centreYc G.S G.n G.mw G.hmw G.hC Y ⊆ Z),
      tilde G.S (gridSide G.S (G.S.L ^ G.S.mM) G.n) (centreYc G.S G.n G.mw G.hmw G.hC Y) ⊆ Z →
    ∀ (q : PairOn (N := N) G.S Z), (∀ b, q.1 b ∈ GG.carrier) →
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (G.S.L : ℝ) ^ G.S.mM * (α₀ + α₁) ≤ cg →
    ∀ c : SpaceChoice hG G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) q α₀ α₁,
      G.BgGood (tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y))
        (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart) ∧
      AxGood (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc (centreYc G.S G.n G.mw G.hmw G.hC Y) (G.n + 1)
        G.hjk (hmc.trans G.S.mM_le)) Q.P.m₁ Q.m₁_le (retained_base_cells Q.m₁_le)) (pairConfig G.T q) ∧
      G.BgGood (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) (pairConfig G.S q) := by
  obtain ⟨cA, hcA, HR⟩ := choice_critical_real GG hG hGc hconn hN R₀ P₀ hP₀
  obtain ⟨cx, hcx, HX⟩ := axGood_minimal GG hGc h hh
  obtain ⟨cb, hcb, HB⟩ := WGrid.bgGood_scale GG hGc hN h hh
  refine ⟨min cA (min cx cb), by positivity, ?_⟩
  intro G hSh Q hSL hSame hϱ hmc hRS hMQ hΩ2 hR₂ hMesh hmn Y hYL Z hYZ hYZt q hq α₀ α₁ hα₀ hα₁ hsm c
  have hL1 : (1 : ℝ) ≤ G.S.L := by exact_mod_cast G.S.Lpos
  have hL3 := G.S.three_le_L
  have hYcube : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) G.n) (centreYc G.S G.n G.mw G.hmw G.hC Y) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y : Set (Tor (ellT G.T.L G.T.mT))) : Set (Tor (ellT G.S.L G.S.mT))),
      fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
  have hmw := G.hMw
  have hmw4 := G.hmw4
  have hmM2 : 2 ≤ G.S.mM := by
    have h2 : G.S.L ^ (G.mw + 1) < G.S.L ^ G.S.mM := lt_of_lt_of_le (by have := Nat.pow_pos (n := G.mw + 1) G.S.Lpos; omega) hmw
    have h3 := (Nat.pow_lt_pow_iff_right (by omega : 1 < G.S.L)).1 h2
    omega
  have hLL : (G.S.L : ℝ) ^ 2 ≤ (G.S.L : ℝ) ^ G.S.mM := pow_le_pow_right₀ hL1 hmM2
  have hsα : (G.S.L : ℝ) ^ 2 * α₀ ≤ min cx cb := by
    have h1 := mul_le_mul_of_nonneg_right hLL hα₀.le
    have h2 : 0 ≤ (G.S.L : ℝ) ^ G.S.mM * α₁ := by positivity
    have h3 := hsm.trans (min_le_right _ _)
    linarith only [h1, h2, h3]
  have hsα1 : α₀ ≤ cb := (le_mul_of_one_le_left hα₀.le (one_le_pow₀ hL1)).trans (hsα.trans (min_le_right _ _))
  refine ⟨(HR G Q hSL hSame hϱ hmc hRS hMQ hΩ2 hmn _ Z hYcube hYZ q hq α₀ α₁ hα₀ hα₁ (hsm.trans (min_le_left _ _)) c).2.2, ?_, ?_⟩
  · -- the chains of the minimal sequence
    have hmc1 : 1 ≤ Q.mc := by
      by_contra h0
      have h1 : Q.mc = 0 := by omega
      rw [h1, pow_zero] at hMesh
      have h2 : 3 * 2 * 1 ≤ G.S.L * Q.P.R₂ * G.S.L ^ Q.P.m₁ :=
        Nat.mul_le_mul (Nat.mul_le_mul hL3 hR₂) (Nat.one_le_pow _ _ G.S.Lpos)
      omega
    obtain ⟨C, hC, hCe⟩ := hYcube
    have hX : IsCubeUnion G.T (gridSide G.T (G.T.L ^ Q.mc) (G.S.mM - Q.mc + G.n)) (centreYc G.S G.n G.mw G.hmw G.hC Y) := by
      have e : gridSide G.T (G.T.L ^ Q.mc) (G.S.mM - Q.mc + G.n) = gridSide G.S (G.S.L ^ G.S.mM) G.n := by
        show ((G.S.L ^ Q.mc : ℕ) : ℝ) * sp G.S.L G.S.k (G.S.mM - Q.mc + G.n) = ((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n
        unfold sp
        push_cast
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, show Q.mc + (G.S.mM - Q.mc + G.n) = G.S.mM + G.n by omega]
      rw [e]; exact ⟨C, hC, hCe⟩
    have hj1 : 1 ≤ G.S.mM - Q.mc + G.n := by
      have h1 : G.S.L ^ Q.mc < G.S.L ^ G.S.mM := lt_of_lt_of_le (by
        have h2 := Nat.pow_pos (n := Q.mc) G.S.Lpos
        have h3 : 2 * G.S.L ^ Q.mc ≤ 2 * (27 + G.S.L) * G.S.L ^ Q.mc := Nat.mul_le_mul_right _ (by omega)
        omega) hMQ
      have h2 := (Nat.pow_lt_pow_iff_right (by omega : 1 < G.S.L)).1 h1
      omega
    have hWide := minimal_support_collar G.T (m₁ := Q.P.m₁) hj1 (by omega) G.hjk (hmc.trans G.S.mM_le) hX hMesh
    exact HX G.T hSh G.hjk (hmc.trans G.S.mM_le) Q.m₁_le hmc1 (retained_base_cells Q.m₁_le) hWide hR₂ hYZ q.1 _ rfl α₀ hα₀.le
      (hsα.trans (min_le_left _ _)) hq (fun μ ν x hμν hP => c.rep.plaq_bound μ ν x hμν hP)
  · -- the pair on `Y`
    have hs0 : 0 < gridSide G.S (G.S.L ^ G.S.mM) G.n := gridSide_pos G.S G.S.mM G.n
    have hIG : LatticeKappa.IsGField GG (pairConfig G.S q) := supportedConfigValue_isGField G.S GG (fineSet G.S Z) q.1 hq
    refine HB G hSh hIG hα₀.le hsα1 _ (fineSet G.S Z) (G.n + 1) (Nat.le_succ _) G.hjk (fun x hx y hy => ?_) (fun μ ν x hP => ?_)
    · refine hYZt (mem_tilde_of_near G.S hs0 (show 0 < 2 * G.S.L ^ (G.S.mT + G.S.k - (G.S.mM + G.n)) by
        have := G.S.Lpos; positivity) (ellT_eq_gridSide G.S hmn) hYcube hx ?_)
      have h1 : dist (G.S.ef y) (G.S.ef x) = (Blocks.dinf y x : ℝ) * a0 G.S := dist_ef_eq (S := G.S) y x
      have h2 : 12 * G.S.L ^ (G.mw + G.n) < G.S.L ^ (G.S.mM + G.n) := by
        have h3 : 80 * G.S.L ^ (G.mw + 1) * G.S.L ^ G.n ≤ G.S.L ^ G.S.mM * G.S.L ^ G.n := Nat.mul_le_mul_right _ hmw
        rw [← pow_add] at h3
        have h4 : G.S.L ^ (G.mw + G.n) ≤ G.S.L ^ (G.mw + 1) * G.S.L ^ G.n := by
          rw [← pow_add]; exact Nat.pow_le_pow_right G.S.Lpos (by omega)
        have h5 := Nat.pow_pos (n := G.mw + G.n) G.S.Lpos
        rw [mul_assoc] at h3
        omega
      have h6 : (Blocks.dinf y x : ℝ) < ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) := by exact_mod_cast lt_of_le_of_lt hy h2
      refine h1.trans_lt ?_
      refine (mul_lt_mul_of_pos_right h6 (a0_pos G.S)).trans_eq ?_
      unfold gridSide a0 sp
      push_cast
      ring
    · by_cases hμν : μ = ν
      · subst hμν
        have h1 : plaq (pairConfig G.S q) μ μ x = 1 := LatticePaths.plaq_self _ _
        refine (le_of_eq ((congrArg (fun M : (Matrix (Fin N) (Fin N) ℂ)ˣ => hs ((M : Matrix (Fin N) (Fin N) ℂ) - 1)) h1).trans
          (by rw [Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]))).trans (by positivity)
      · refine (c.rep.plaq_bound μ ν x hμν hP).trans (le_of_eq ?_)
        congr 1
        have ha := a0_pos G.S
        show (a0 G.S / sp G.S.L G.S.k (G.n + 1)) ^ 2 = (((G.S.L : ℝ) ^ 2)⁻¹) ^ (G.n + 1)
        have hL : (0 : ℝ) < G.S.L := by exact_mod_cast G.S.Lpos
        rw [WalkFamilies.sp_eq_a0 (G.n + 1), div_mul_cancel_right₀ ha.ne', inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

end RetainedUnit
end CoreLean
