module

public import CoreLean.GX7

@[expose] public section

/-! # `lem:g-walks`: the family of `𝒯⁵_{□,κ}` with uniform constants

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968), `𝒯⁵_□`: at the configurations small on `□̃⁹`
with `α + α₁ ≤ c` the inputs of `gwT5_family` hold: the cone conditions and the units (`cube_inputs_adm`,
`clipped_cube_unitG`) and the block bound (`gwT5_HB_adm`) with the block bound of `𝒢_□` (`gwG_HB_adm`). The summation on
the local sequence is `sum_dB_le` there (`(R L^{m_M})_□ = L^e`, `cubeT_RL`; `r₁`, `c₁` those of the given sequence),
under `r₁(1, ρ/16) ≤ L^e`; the rate `ρ ≤ min(θ_C, ⅞δ_sf,0, ⅞δ_sf,1)`, `32 log L/L^e ≤ ρ`, and the summation on the
given sequence at `ρ/32` are hypotheses.
* `gwT5_family_U`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse SmallFieldDecay SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Classical in
/-- **The family of `𝒯⁵_{□,κ}`** on `𝔔_w(c_w)` for every `c_w ≤ c`, sources (`1`-forms) → sources, with the constants
`(t5Const, 0, ρ/32)`, `b_𝒢` the number of `gwG_family_U`. -/
theorem gwT5_family_U (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (κ : Fin 4) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c cb a : ℝ, 0 < c ∧ 0 ≤ a ∧ ∃ KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ C : ℝ, 0 ≤ C ∧
      ∀ S : SeqDom, hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ρ cS : ℝ}, 0 < ρ → ρ ≤ thetaC S N → ρ ≤ 7 / 8 * dsf0 S → ρ ≤ 7 / 8 * dsf1 S N →
        (S.toContSeq).r1 1 (ρ / 16) ≤ ((S.L ^ e : ℕ) : ℝ) →
        32 * (Real.log S.L / ((S.L ^ e : ℕ) : ℝ)) ≤ ρ →
        (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 / 2 / 2 / 2 / 2 * dB S y z)) ≤ cS) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ), 2 ≤ RW → ∀ {cw : ℝ}, cw ≤ c →
      ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
        (∀ q, (ω q).cubes = [(q.1, 2)]) ∧
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (t5Const S N (S.L : ℝ)
            (SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)))
            (SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N * Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) a))
            (KcC S N) ((S.toContSeq).c1 1 (ρ / 16)) ρ
            (gwGbE S N e m' (776 * max C 3 * S.L + 3) (WalkLocal.gwA S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb))
              (WalkLocal.gwB S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * cb)) (7 / 8 * dsf1 S N)) cS) 0
          (ρ / 2 / 2 / 2 / 2 / 2) ω
          (fun _ => t5Const S N (S.L : ℝ)
            (SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)))
            (SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N * Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) a))
            (KcC S N) ((S.toContSeq).c1 1 (ρ / 16)) ρ
            (gwGbE S N e m' (776 * max C 3 * S.L + 3) (WalkLocal.gwA S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb))
              (WalkLocal.gwB S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * cb)) (7 / 8 * dsf1 S N)) cS)
          (fun q => oneCubeG hD (fun q hq U => gwT5 hme heM hD hG κ U hq) q.1) ∧
        ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
          IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
            oneCubeG hD (fun q hq U => gwT5 hme heM hD hG κ U hq) q.1) Φ
            (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
              oneCubeG hD (fun q hq U => gwT5 hme heM hD hG κ U hq) q Φ) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨m1, hm1, c1, hc1, KoW, CW', Koₜ, Cₜ, KoW₂, CW'₂, Koₜ₂, Cₜ₂, C, hC, hHBu⟩ :=
    gwG_HB_adm G hGc hG hN hconn h₀ hh₀
  obtain ⟨m2, hm2, c2, hc2, hInU⟩ := cube_inputs_adm G hGc hG hconn h₀ hh₀
  obtain ⟨m3, hm3, a3, ha3, hUG⟩ := clipped_cube_unitG G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨m4, hm4, c4, a, hc4, ha, hT5⟩ := gwT5_HB_adm G hGc hG hconn h₀ hh₀ κ
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = ((2 * h₀ + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = min c1 (min c2 (min c4 (min (1 / 32) (a3 / (18 * Lr ^ 2))))) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hcd]; exact lt_min hc1 (lt_min hc2 (lt_min hc4 (lt_min (by norm_num) (by positivity))))
  refine ⟨max m1 (max m2 (max m3 m4)), le_trans hm1 (le_max_left _ _), c, c1, a, hcpos, ha, KoW, CW', Koₜ, Cₜ,
    KoW₂, CW'₂, Koₜ₂, Cₜ₂, C, hC, ?_⟩
  intro S hSh hM3 hRM21 hnn hML hM hR e m' hme heM he hm hRe ρ cS hρ hρθ hρδ hρκ hr1T hεT hsum ΩD hD hWD RW hRW cw hcw
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hm1' : m1 ≤ m' := le_trans (le_max_left _ _) hm
  have hm2' : m2 ≤ m' := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm3' : m3 ≤ m' :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
  have hm4' : m4 ≤ m' :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
  have hmm : 2 ≤ m' := hm1.trans hm1'
  have hc1' : c ≤ c1 := hcd ▸ min_le_left _ _
  have hc2' : c ≤ c2 := hcd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hc4' : c ≤ c4 := hcd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h32 : c ≤ 1 / 32 :=
    hcd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hca : 18 * (S.L : ℝ) ^ 2 * c ≤ a3 := by
    have h1 : c ≤ a3 / (18 * Lr ^ 2) :=
      hcd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hpos : 0 < 18 * Lr ^ 2 := by positivity
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hpow : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hL0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    calc 2 * (S.L : ℝ) ≤ 21 * (S.L : ℝ) * 1 := by linarith
      _ ≤ 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := hRM21
  have hmM : 2 ≤ S.mM := by omega
  have hA : 0 ≤ WalkLocal.gwA S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c1) := abs_nonneg _
  have hB : 0 ≤ WalkLocal.gwB S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * c1) := abs_nonneg _
  have hκ : 0 < 7 / 8 * dsf1 S N := mul_pos (by norm_num) (dsf1_pos S N)
  have hKh : (0 : ℝ) ≤ 776 * max C 3 * S.L + 3 := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have ha0 := SequenceAverages.a0_pos S
  have hbG : 0 ≤ gwGbE S N e m' (776 * max C 3 * S.L + 3) (WalkLocal.gwA S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c1))
      (WalkLocal.gwB S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * c1)) (7 / 8 * dsf1 S N) := by
    have hκ' := hκ.le
    unfold gwGbE
    positivity
  have hδ0 : 0 ≤ dsf0 S := (dsf0_pos S).le
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hCN : (0 : ℝ) ≤ 4 * N * (S.L : ℝ) ^ 4 := by positivity
  have hCv := (SFBounds.consts_nonneg S hδ0 hCs hCN (le_refl 0)).2.2
  have hCg := (SFBounds.consts_nonneg S hδ0 hCs hCN ha).2.1
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hK := KcC_nonneg S N
  have hcS : 0 ≤ cS := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have hcT : 0 ≤ (S.toContSeq).c1 1 (ρ / 16) := by unfold Summation.ContSeq.c1; positivity
  have hb : 0 ≤ t5Const S N (S.L : ℝ)
      (SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)))
      (SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N * Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) a))
      (KcC S N) ((S.toContSeq).c1 1 (ρ / 16)) ρ
      (gwGbE S N e m' (776 * max C 3 * S.L + 3) (WalkLocal.gwA S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c1))
        (WalkLocal.gwB S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * c1)) (7 / 8 * dsf1 S N)) cS := by
    unfold t5Const; positivity
  refine gwT5_family hme heM hD G hG κ he hmm hnn hML hRM hmM RW hRW (c := c) hcw hb
    (by positivity) ?_ ?_ ?_
  · intro q hq U α α₁ hα hα₁ hac hs
    exact hInU S hSh hnn hM hR hme heM he hm2' hRe hD hq U hα hα₁ (hac.trans hc2') hs
  · intro q hq U α α₁ hα hα₁ hac hs
    obtain ⟨hCone, hKF, hKM, -⟩ := hInU S hSh hnn hM hR hme heM he hm2' hRe hD hq U hα hα₁ (hac.trans hc2') hs
    have hSmall5 : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁ :=
      (smallOn_of_smallCfg hs).mono (tcube_mono S q.1 _ (by norm_num))
    have hKG := hUG S hSL hM hR hme heM he hm3' hRe' hD Fact.out U α α₁ hα hα₁ (hac.trans h32)
      ((mul_le_mul_of_nonneg_left hac (by positivity)).trans hca) q hq hSmall5
    exact ⟨hCone, hKF, hKM, hKG⟩
  · intro q hq U α α₁ hα hα₁ hac hs
    have h := hHBu S hSh hRM21 hnn hML hM hR hme heM he hm1' hRe hD hq (cubeT_RM hme heM hD hq he)
      (cubeT_nT hme heM hD hq hmm) U hα hα₁ (hac.trans hc1') hs
    rw [gwA_cubeT (inD_of_inDdir S hM hR hD hq) hme heM, gwB_cubeT (inD_of_inDdir S hM hR hD hq) hme heM,
      dsf1_congr (S := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (S' := S) rfl N,
      gwGb_cubeT (inD_of_inDdir S hM hR hD hq) hme heM] at h
    have hsumT : ∀ y : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
        ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
          Real.exp (-(ρ / 16 * dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) y z)) ≤
          (S.toContSeq).c1 1 (ρ / 16) := fun y => by
      have h1 := sum_dB_le (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (by positivity : 0 < ρ / 16)
        (by rw [r1_cubeT, cubeT_RL hme heM hD hq]; exact hr1T) y
      rwa [c1_cubeT] at h1
    have hεTl : 32 * (Real.log (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L /
        ((((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))) ≤ ρ := by
      rw [cubeT_RL hme heM hD hq]; exact hεT
    have h5 := hT5 S hSh hM3 hRM21 hnn hM hR hme heM he hm4' hRe hD hq (cubeT_RM hme heM hD hq he)
      (cubeT_nT hme heM hD hq hmm) U hα hα₁ (hac.trans hc4') hs hρ.le hρθ hρδ hbG hρκ hεTl hsumT hsum h
    rw [Cv_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM,
      Cg_congr (S := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (S' := S) rfl] at h5
    exact h5

end WalkFamilies
end CoreLean

end
