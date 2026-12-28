module

public import CoreLean.GD29b

@[expose] public section

/-! # `lem:g-walks`: the families of the vector factors with normalised constants

The analogues of `GD29b` for `𝒵^u_□`, `𝒯⁵_□`, `𝒢_□`, `K(h_□)G_□h_□`, `P_{□,1}(h_□)G_□h_□` and `h_□G_□h_□` (with the
expansion of `G_0 = Σ_□ 𝓕_□`). The rates of `𝒵^u_□` and `𝒯⁵_□` are `θ = thZU` and `ρ = rhoT`, the summation constants
`c₁(½, θ)` and `c₁(½, ρ/16)`.
* `nfZU`, `nfT5`, `nfGG`, `nfK`, `nfCf`, `nfF`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

theorem nfZU (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (R₀ : SeqDom) :
    ∃ m₀ : ℕ, ∃ c n : ℝ, 0 < c ∧ 0 ≤ n ∧
      ∀ S : SeqDom, S.L = R₀.L → hS S = h₀ → 3 ≤ S.mM → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ c → δ ≤ thZU N R₀ / 2 / 2 →
      (S.toContSeq).r1 (1 / 2) (thZU N R₀) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (n / (S.L : ℝ) ^ S.mM) 1 δ (cubeWalk hD RW 2 hRW) b
          (fun q Φ => oneCubeG hD (fun q hq U => gwZU hme heM hD hG hq U) q.1 Φ) := by
  obtain ⟨m₀, -, c, cb, hc, KoW, CW', Koₜ, Cₜ, KoW₂, CW'₂, Koₜ₂, Cₜ₂, C, hC, hU⟩ :=
    gwZU_family_U G hGc hG (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) hconn h₀ hh₀
  have hth : ∀ T : SeqDom, 0 < thZU N T := fun T => by
    unfold thZU
    exact lt_min (by have := dsf1_pos T N; positivity) (by have := dsf0_pos T; positivity)
  refine ⟨m₀, c, nZUf N (nGf N C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ R₀) R₀, hc, ?_, ?_⟩
  · have := Cv_nonneg R₀ N (dsf0 R₀)
    have := nGf_nonneg N R₀ C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂
    have := hth R₀
    have := c1_nonneg (S := R₀) (1 / 2) (thZU N R₀)
    unfold nZUf
    positivity
  intro S hSL hSh hM3 hL2 hRM hnn hM hR e m' hme heM he hm h21 ΩD hD hWD RW hRW cw δ hcw hδ hr
  have hθ := thZU_congr N hSL
  have hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(thZU N S / 2 * dB S y z)) ≤
      (S.toContSeq).c1 (1 / 2) (thZU N S) := fun y => by
    have h := sum_dB_gen S (α := 1 / 2) (δ := thZU N S) (by norm_num) (hth S) (by rw [hθ]; exact hr) y
    refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_) h
    congr 2
    ring
  obtain ⟨ω, hcω, hf, -⟩ := hU S hSh hM3 hRM hnn hL2 hM hR hme heM he hm h21 (hth S) (min_le_left _ _)
    (min_le_right _ _) hsum hD RW hRW hcw
  have hbG : 0 ≤ gwGbE S N e m' (776 * max C 3 * S.L + 3) (WalkLocal.gwA S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb))
      (WalkLocal.gwB S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * cb)) (7 / 8 * dsf1 S N) := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    have := SequenceAverages.a0_pos S
    unfold gwGbE WalkLocal.gwA WalkLocal.gwB
    positivity
  obtain rfl : ω = (cubeWalk hD RW 2 hRW) := funext fun q => RWalk.ext_cubes (hcω q)
  refine ⟨_, (hf.mono_rate src1_nonneg ?_).mono_const ?_⟩
  · rw [hθ]
    exact hδ
  · refine (zUConst_le' S (mul_nonneg (Real.sqrt_nonneg _) (Cv_nonneg S N _)) hbG
      (gwG_const N S e m' C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂) (c1_nonneg (S := S) _ _) (hth S)).trans
      (le_of_eq ?_)
    rw [← nGf_congr N hSL, ← nZUf_congr N hSL]
    rfl

theorem nfT5 (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (R₀ : SeqDom) (κ : Fin 4) :
    ∃ m₀ : ℕ, ∃ c n : ℝ, 0 < c ∧ 
      ∀ S : SeqDom, S.L = R₀.L → hS S = h₀ → 3 ≤ S.mM → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ c → δ ≤ rhoT N R₀ / 2 / 2 / 2 / 2 / 2 →
      (S.toContSeq).r1 (1 / 2) (rhoT N R₀ / 16) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (R₀.toContSeq).r1 1 (rhoT N R₀ / 16) ≤ ((S.L ^ e : ℕ) : ℝ) →
      32 * (Real.log S.L / ((S.L ^ e : ℕ) : ℝ)) ≤ rhoT N R₀ →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (SequenceAverages.a0 S * (n / (S.L : ℝ) ^ S.mM)) 0 δ (cubeWalk hD RW 2 hRW) b
          (fun q Φ => oneCubeG hD (fun q hq U => gwT5 hme heM hD hG κ U hq) q.1 Φ) := by
  obtain ⟨m₀, -, c, cb, aP, hc, haP, KoW, CW', Koₜ, Cₜ, KoW₂, CW'₂, Koₜ₂, Cₜ₂, C, hC, hU⟩ :=
    gwT5_family_U G hGc hG (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) hconn h₀ hh₀ κ
  have hρ : ∀ T : SeqDom, 0 < rhoT N T := fun T => by
    unfold rhoT thZU
    exact lt_min (thetaC_pos T N) (lt_min (by have := dsf1_pos T N; positivity) (by have := dsf0_pos T; positivity))
  refine ⟨m₀, c, nTf N aP (nGf N C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ R₀) R₀, hc, ?_⟩
  intro S hSL hSh hM3 hL2 hRM hnn hM hR e m' hme heM he hm h21 ΩD hD hWD RW hRW cw δ hcw hδ hr hre hlog
  have hθ := rhoT_congr N hSL
  have hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(rhoT N S / 2 / 2 / 2 / 2 / 2 * dB S y z)) ≤
      (S.toContSeq).c1 (1 / 2) (rhoT N S / 16) := fun y => by
    have h := sum_dB_gen S (α := 1 / 2) (δ := rhoT N S / 16) (by norm_num) (by have := hρ S; positivity)
      (by rw [hθ]; exact hr) y
    refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_) h
    congr 2
    ring
  have h1 : rhoT N S ≤ thetaC S N := min_le_left _ _
  have h2 : rhoT N S ≤ 7 / 8 * dsf0 S := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : rhoT N S ≤ 7 / 8 * dsf1 S N := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨ω, hcω, hf, -⟩ := hU S hSh hM3 hRM hnn hL2 hM hR hme heM he hm h21 (hρ S) h1 h2 h3
    (by rw [hθ, r1_congrL hSL]; exact hre) (by rw [hθ]; exact hlog) hsum hD RW hRW hcw
  have hbG : 0 ≤ gwGbE S N e m' (776 * max C 3 * S.L + 3) (WalkLocal.gwA S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb))
      (WalkLocal.gwB S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * cb)) (7 / 8 * dsf1 S N) := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    have := SequenceAverages.a0_pos S
    unfold gwGbE WalkLocal.gwA WalkLocal.gwB
    positivity
  obtain rfl : ω = (cubeWalk hD RW 2 hRW) := funext fun q => RWalk.ext_cubes (hcω q)
  refine ⟨_, (hf.mono_rate src1_nonneg ?_).mono_const ?_⟩
  · rw [hθ]
    exact hδ
  · refine (t5_const N S haP hbG (gwG_const N S e m' C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂)).trans
      (le_of_eq ?_)
    rw [← nGf_congr N hSL, ← nTf_congr N hSL]

theorem nfGG (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (R₀ : SeqDom) :
    ∃ m₀ : ℕ, ∃ c n : ℝ, 0 < c ∧ 0 ≤ n ∧
      ∀ S : SeqDom, S.L = R₀.L → hS S = h₀ → 3 ≤ S.mM → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ c → δ ≤ 7 / 8 * dsf1 R₀ N →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (n) 1 δ (cubeWalk hD RW 0 (Nat.zero_le _)) b
          (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ) := by
  obtain ⟨m₀, -, c, cb, hc, KoW, CW', Koₜ, Cₜ, KoW₂, CW'₂, Koₜ₂, Cₜ₂, C, hC, hU⟩ :=
    gwG_family_U G hGc hG (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) hconn h₀ hh₀
  refine ⟨m₀, c, nGf N C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ R₀, hc,
    nGf_nonneg N R₀ C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂, ?_⟩
  intro S hSL hSh hM3 hL2 hRM hnn hM hR e m' hme heM he hm h21 ΩD hD hWD RW hRW cw δ hcw hδ
  obtain ⟨ω, hcω, hf, -⟩ := hU S hSh hRM hnn hL2 hM hR hme heM he hm h21 hD RW hcw
  obtain rfl : ω = (cubeWalk hD RW 0 (Nat.zero_le _)) := funext fun q => RWalk.ext_cubes (hcω q)
  refine ⟨_, (hf.mono_rate src1_nonneg ?_).mono_const ?_⟩
  · rw [dsf1_congr hSL]
    exact hδ
  · rw [← nGf_congr N hSL]
    exact gwG_const N S e m' C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂

theorem nfK (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (R₀ : SeqDom) :
    ∃ m₀ : ℕ, ∃ c n : ℝ, 0 < c ∧ 
      ∀ S : SeqDom, S.L = R₀.L → hS S = h₀ → 3 ≤ S.mM → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ c → δ ≤ 7 / 8 * dsf1 R₀ N →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (n / (S.L : ℝ) ^ S.mM) 0 δ (cubeWalk hD RW 0 (Nat.zero_le _)) b
          (fun q Φ => oneCubeG hD (fun q _ U => gwKc hme heM hD hG U q) q.1 Φ) := by
  obtain ⟨m₀, -, c, cb, hc, KoW, CW', Koₜ, Cₜ, C1, C2, hC2, hU⟩ := gwK_family_U G hGc hG hconn h₀ hh₀
  refine ⟨m₀, c, nKf N KoW CW' Koₜ Cₜ C1 C2 cb R₀, hc, ?_⟩
  intro S hSL hSh hM3 hL2 hRM hnn hM hR e m' hme heM he hm h21 ΩD hD hWD RW hRW cw δ hcw hδ
  obtain ⟨ω, hcω, hf, -⟩ := hU S hSh hRM hnn hL2 hM3 hM hR hme heM he hm h21 hD RW hcw
  obtain rfl : ω = (cubeWalk hD RW 0 (Nat.zero_le _)) := funext fun q => RWalk.ext_cubes (hcω q)
  refine ⟨_, (hf.mono_rate src1_nonneg ?_).congr_params ?_ rfl rfl⟩
  · rw [dsf1_congr hSL]
    exact hδ
  · rw [gwK_const, nKf_congr N hSL]

theorem nfCf (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (R₀ : SeqDom) :
    ∃ m₀ : ℕ, ∃ c n : ℝ, 0 < c ∧ 
      ∀ S : SeqDom, S.L = R₀.L → hS S = h₀ → 3 ≤ S.mM → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ c → δ ≤ gwCrate R₀ N / 4 / 4 →
      (R₀.toContSeq).r1 1 (gwCrate R₀ N / 64) ≤ ((S.L ^ e : ℕ) : ℝ) →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (n / (S.L : ℝ) ^ S.mM) 0 δ (cubeWalk hD RW 2 hRW) b
          (fun q Φ => oneCubeG hD (fun q _ U => gwC hG hM hR hme heM hD U q) q.1 Φ) := by
  obtain ⟨m₀, -, c, cb, hc, KoW, CW', Koₜ, Cₜ, C1, hC1, hU⟩ := gwC_family_U G hGc hG hconn h₀ hh₀
  refine ⟨m₀, c, nCff N KoW CW' Koₜ Cₜ C1 cb R₀, hc, ?_⟩
  intro S hSL hSh hM3 hL2 hRM hnn hM hR e m' hme heM he hm h21 ΩD hD hWD RW hRW cw δ hcw hδ hre
  obtain ⟨ω, hcω, hf, -⟩ := hU S hSh hRM hnn hL2 hM3 hM hR hme heM he hm h21
    (by rw [gwCrate_congr hSL, r1_congrL hSL]; exact hre) hD RW hRW hcw
  obtain rfl : ω = (cubeWalk hD RW 2 hRW) := funext fun q => RWalk.ext_cubes (hcω q)
  refine ⟨_, (hf.mono_rate src1_nonneg ?_).congr_params ?_ rfl rfl⟩
  · rw [gwCrate_congr hSL]
    exact hδ
  · rw [gwC_const, nCff_congr N hSL]

theorem nfF (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (R₀ : SeqDom) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ m₀ : ℕ, ∃ c n : ℝ, 0 < c ∧ 
      ∀ S : SeqDom, S.L = R₀.L → hS S = h₀ → 3 ≤ S.mM → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ c → δ ≤ 7 / 8 * dsf1 R₀ N / 2 →
      10 * S.L ^ S.mM < S.L ^ S.mT → S.toContSeq.r1 (3 / 8) (dsf0 R₀) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
        (∀ q, ((cubeWalk hD RW 0 (Nat.zero_le _)) q).first.2 = 0) ∧ (∀ q, ((cubeWalk hD RW 0 (Nat.zero_le _)) q).first.1 = q.1) ∧
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (n) 1 δ (cubeWalk hD RW 0 (Nat.zero_le _)) b
          (fun q Φ => oneCubeG hD (fun q _ U => gwF hM hR hme heM hD hG U q) q.1 Φ) ∧
        ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
          IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ =>
            oneCubeG hD (fun q _ U => gwF hM hR hme heM hD hG U q) q.1 Φ) Φ
            (LinearMap.toContinuousLinearMap (WalkIdentities.G0 (fun q => HL (hWDir S hM hR hD q))
              (vectorCubeGreen hM hR hme heM hD hG Φ.U))) := by
  obtain ⟨m₀, -, c, cb, hc, KoW, CW', Koₜ, Cₜ, KoW₂, CW₂, Koₜ₂, Cₜ₂, C1, C2, hC1, hC2, hU⟩ :=
    gwF_family_U G hGc hG hconn h₀ hh₀ hβ0 hβ1
  refine ⟨m₀, c, nB0f N KoW CW' Koₜ Cₜ KoW₂ CW₂ Koₜ₂ Cₜ₂ C1 C2 cb β R₀, hc, ?_⟩
  intro S hSL hSh hM3 hL2 hRM hnn hM hR e m' hme heM he hm h21 ΩD hD hWD RW hRW cw δ hcw hδ hT10 hr
  obtain ⟨ω, hωc, hf, hx⟩ := hU S hSh hL2 hM3 hT10 hRM (by rw [dsf0_congr hSL]; exact hr) hnn hM hR hme heM he hm h21 hD
    RW hcw
  obtain rfl : ω = (cubeWalk hD RW 0 (Nat.zero_le _)) := funext fun q => RWalk.ext_cubes (hωc q)
  refine ⟨_, fun q => by simp [RWalk.first, hωc q], fun q => by simp [RWalk.first, hωc q], (hf.mono_rate src1_nonneg ?_).congr_params ?_ rfl rfl,
    fun Φ hΦ => ?_⟩
  · rw [dsf1_congr hSL]
    exact hδ
  · rw [gwF_const, nB0f_congr N hSL]
  · rw [G0_eq_sum hme heM hD hG Φ]
    exact hx Φ hΦ

end WalkFamilies
end CoreLean

end
