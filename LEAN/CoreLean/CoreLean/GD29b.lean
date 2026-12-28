module

public import CoreLean.GD29a

@[expose] public section

/-! # `lem:g-walks`: the families of the scalar factors with normalised constants

For each family of a scalar factor of `R_G` (`𝒜_□`, `ℬ_□`, `𝒵^P_□`, `𝒬¹_□`, `𝒵^ρ_□`, `𝒵^ρ'_□`, `ρ₁`), a version of its
uniform family (`*_family_U`) on sources, at an arbitrary rate below its own, with the constant `a₀^k·n` or `n/M_w`
where `n` is the number of `GD29a` at a reference sequence with the same `L`.
* `sum_dB_gen`, `nfA`, `nfB`, `nfZP`, `nfQ1`, `nfZR`, `nfZR2`, `nfRho`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities
open scoped Classical

/-- **`eq:summation` on the points of `𝐁`**: `Σ_z e^{-αδ d(y,z)} ≤ c₁(α, δ)`. -/
lemma sum_dB_gen (S : SeqDom) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hr : (S.toContSeq).r1 α δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (y : Bp S) :
    ∑ z : Bp S, Real.exp (-(α * δ * dB S y z)) ≤ (S.toContSeq).c1 α δ := by
  have h := S.summation_fine (α := α) (δ := δ) hα hδ hr y.2
  rw [Finset.sum_subtype _ (fun _ => Iff.rfl)] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_) h
  simp only [dB]

variable {N : ℕ} [NeZero N]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

theorem nfA (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (R₀ : SeqDom) (κ : Fin 4) :
    ∃ m₀ : ℕ, ∃ c n : ℝ, 0 < c ∧ 0 ≤ n ∧
      ∀ S : SeqDom, S.L = R₀.L → hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ c → δ ≤ 7 / 8 * dsf0 R₀ →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
        IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (SequenceAverages.a0 S * n) 1 δ (cubeWalk hD RW 2 hRW) b
          (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ) := by
  obtain ⟨m₀, -, c, a, hc, ha, hU⟩ := gwA_family_U G hGc hG hconn h₀ hh₀ κ
  refine ⟨m₀, c, nAf N a R₀, hc, ?_, ?_⟩
  · have := Cg_nonneg' N R₀ (dsf0 R₀) a ha
    have := dsf0_pos R₀
    unfold nAf
    positivity
  intro S hSL hSh hM3 hRM hnn hM hR e m' hme heM he hm h21 ΩD hD hWD RW hRW cw δ hcw hδ
  obtain ⟨ω, hcω, hf, -⟩ := hU S hSh hRM hnn hM hR hme heM he hm h21 hD RW hRW hcw
  obtain rfl : ω = (cubeWalk hD RW 2 hRW) := funext fun q => RWalk.ext_cubes (hcω q)
  refine ⟨_, (hf.src_in.mono_rate (fun U f y => sourceKind_nonneg U f y) ?_).congr_params ?_ rfl rfl⟩
  · rw [dsf0_congr hSL]
    exact hδ
  · rw [gwA_const, nAf_congr N hSL]

theorem nfB (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (R₀ : SeqDom) (κ : Fin 4) :
    ∃ m₀ : ℕ, ∃ c n : ℝ, 0 < c ∧ 0 ≤ n ∧
      ∀ S : SeqDom, S.L = R₀.L → hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ c → δ ≤ thetaC R₀ N / 2 →
      (S.toContSeq).r1 (1 / 2) (thetaC R₀ N / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * thetaC R₀ N / 2 →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
        IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (SequenceAverages.a0 S * n) (-3) δ (cubeWalk hD RW 2 hRW) b
          (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwB hme heM hD hG κ U hq) q.1 Φ) := by
  obtain ⟨m₀, -, c, a, hc, ha, hU⟩ := gwB_family_U G hGc hG hconn h₀ hh₀ κ
  refine ⟨m₀, c, nBf N a R₀, hc, ?_, ?_⟩
  · have := Cg_nonneg' N R₀ (dsf0 R₀) a ha
    have := dsf0_pos R₀
    have := c1_nonneg (S := R₀) (1 / 2) (thetaC R₀ N / 2)
    have : 0 < xiC N := by unfold xiC; positivity
    unfold nBf nAf
    positivity
  intro S hSL hSh hM3 hRM hnn hM hR e m' hme heM he hm h21 ΩD hD hWD RW hRW cw δ hcw hδ hr hlog
  have hθ := thetaC_congrL hSL N
  have hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * thetaC S N / 2 * dB S y z)) ≤
      (S.toContSeq).c1 (1 / 2) (thetaC S N / 2) := fun y => by
    have h := sum_dB_gen S (α := 1 / 2) (δ := thetaC S N / 2) (by norm_num)
      (by have := thetaC_pos S N; positivity) (by rw [hθ]; exact hr) y
    refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_) h
    congr 2
    ring
  obtain ⟨ω, hcω, hf, -⟩ := hU S hSh hRM hnn hsum (by rw [hθ]; exact hlog) hM hR hme heM he hm h21 hD RW hRW hcw
  obtain rfl : ω = (cubeWalk hD RW 2 hRW) := funext fun q => RWalk.ext_cubes (hcω q)
  refine ⟨_, (hf.mono_rate (fun U f y => sourceKind_nonneg U f y) ?_).congr_params ?_ rfl rfl⟩
  · rw [hθ]
    exact hδ
  · rw [gwB_const, nBf_congr N hSL]

theorem nfZP (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (R₀ : SeqDom) :
    ∃ m₀ : ℕ, ∃ c n : ℝ, 0 < c ∧ 0 ≤ n ∧
      ∀ S : SeqDom, S.L = R₀.L → hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ c → δ ≤ 7 / 8 * dsf0 R₀ / 2 →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
        IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (n / (S.L : ℝ) ^ S.mM) 0 δ (cubeWalk hD RW 2 hRW) b
          (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZP hme heM hD hq U) q.1 Φ) := by
  obtain ⟨m₀, -, c, hc, hU⟩ := gwZP_family_U G hGc hG hconn h₀ hh₀
  refine ⟨m₀, c, nZPf N R₀, hc, ?_, ?_⟩
  · have := Cv_nonneg R₀ N (dsf0 R₀)
    have := dsf0_pos R₀
    unfold nZPf
    positivity
  intro S hSL hSh hM3 hRM hnn hM hR e m' hme heM he hm h21 ΩD hD hWD RW hRW cw δ hcw hδ
  obtain ⟨ω, hcω, hf, -⟩ := hU S hSh hM3 hRM hnn hM hR hme heM he hm h21 hD RW hRW hcw
  obtain rfl : ω = (cubeWalk hD RW 2 hRW) := funext fun q => RWalk.ext_cubes (hcω q)
  refine ⟨_, (hf.src_in.mono_rate (fun U f y => sourceKind_nonneg U f y) ?_).mono_const ?_⟩
  · rw [dsf0_congr hSL]
    exact hδ
  · rw [← nZPf_congr N hSL]
    exact zP_const N S

theorem nfQ1 (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (R₀ : SeqDom) :
    ∃ m₀ : ℕ, ∃ c n : ℝ, 0 < c ∧ 0 ≤ n ∧
      ∀ S : SeqDom, S.L = R₀.L → hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ c → δ ≤ thetaC R₀ N →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
        IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (n) (-4) δ (cubeWalk hD RW 0 (Nat.zero_le _)) b
          (fun q Φ => oneCubeT (hD := hD) (fun q _ U => gwQ1E hme heM hD hG U q) q.1 Φ) := by
  obtain ⟨m₀, -, c, hc, hU⟩ := gwQ1E_family_U G hGc hG hconn h₀ hh₀
  refine ⟨m₀, c, nQ1 N, hc, ?_, ?_⟩
  · have : 0 < xiC N := by unfold xiC; positivity
    unfold nQ1
    positivity
  intro S hSL hSh hM3 hRM hnn hM hR e m' hme heM he hm h21 ΩD hD hWD RW hRW cw δ hcw hδ
  obtain ⟨ω, hcω, hf, -⟩ := hU S hSh hRM hnn hM hR hme heM he hm h21 hD RW hcw
  obtain rfl : ω = (cubeWalk hD RW 0 (Nat.zero_le _)) := funext fun q => RWalk.ext_cubes (hcω q)
  refine ⟨_, (hf.src_in.mono_rate (fun U f y => sourceKind_nonneg U f y) ?_).congr_params (q1_const N S) rfl rfl⟩
  rw [thetaC_congrL hSL]
  exact hδ

theorem nfZR (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (R₀ : SeqDom) :
    ∃ m₀ : ℕ, ∃ c n : ℝ, 0 < c ∧ 0 ≤ n ∧
      ∀ S : SeqDom, S.L = R₀.L → hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ c → δ ≤ thetaC R₀ N / 2 / 2 →
      (R₀.toContSeq).r1 1 (dirichletBlockRate R₀ N) ≤ ((S.L ^ e : ℕ) : ℝ) →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
        IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (n / (S.L : ℝ) ^ S.mM) (-4) δ (cubeWalk hD RW 2 hRW) b
          (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR hme heM hD hG hq U) q.1 Φ) := by
  obtain ⟨m₀, -, c, hc, hU⟩ := gwZR_family_U G hGc hG hconn h₀ hh₀
  refine ⟨m₀, c, nZRf N R₀, hc, ?_, ?_⟩
  · have := Cv_nonneg R₀ N (dsf0 R₀)
    have := thetaC_pos R₀ N
    have := c1_nonneg (S := R₀) (1 / 2) (thetaC R₀ N)
    have : 0 < xiC N := by unfold xiC; positivity
    unfold nZRf
    positivity
  intro S hSL hSh hM3 hRM hnn hM hR e m' hme heM he hm h21 ΩD hD hWD RW hRW cw δ hcw hδ hre
  obtain ⟨ω, hcω, hf, -⟩ := hU S hSh hM3 hRM hnn hM hR hme heM he hm h21
    (by rw [CoreLean.WalkLocal.dirichletBlockRate_congr hSL, r1_congrL hSL]; exact hre) hD RW hRW hcw
  obtain rfl : ω = (cubeWalk hD RW 2 hRW) := funext fun q => RWalk.ext_cubes (hcω q)
  refine ⟨_, (hf.src_in.mono_rate (fun U f y => sourceKind_nonneg U f y) ?_).mono_const ?_⟩
  · rw [thetaC_congrL hSL]
    exact hδ
  · rw [← nZRf_congr N hSL]
    exact zR_const N S

theorem nfZR2 (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (R₀ : SeqDom) :
    ∃ m₀ : ℕ, ∃ c n : ℝ, 0 < c ∧ 0 ≤ n ∧
      ∀ S : SeqDom, S.L = R₀.L → hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ c → δ ≤ thetaC R₀ N / 2 / 2 →
      (R₀.toContSeq).r1 1 (dirichletBlockRate R₀ N) ≤ ((S.L ^ e : ℕ) : ℝ) →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
        IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (n / (S.L : ℝ) ^ S.mM) (-2) δ (cubeWalk hD RW 2 hRW) b
          (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR2 hme heM hD hG hq U) q.1 Φ) := by
  obtain ⟨m₀, -, c, hc, hU⟩ := gwZR2_family_U G hGc hG hconn h₀ hh₀
  refine ⟨m₀, c, nZR2f N R₀, hc, ?_, ?_⟩
  · have := Cv_nonneg R₀ N (dsf0 R₀)
    have := thetaC_pos R₀ N
    have := c1_nonneg (S := R₀) (1 / 2) (thetaC R₀ N)
    have := c1_nonneg (S := R₀) 1 (dirichletBlockRate R₀ N)
    have : 0 ≤ max 0 (scalarValueCoeff R₀ N (dsf0 R₀)) := le_max_left _ _
    have : 0 < xiC N := by unfold xiC; positivity
    unfold nZR2f
    positivity
  intro S hSL hSh hM3 hRM hnn hM hR e m' hme heM he hm h21 ΩD hD hWD RW hRW cw δ hcw hδ hre
  obtain ⟨ω, hcω, hf, -⟩ := hU S hSh hM3 hRM hnn hM hR hme heM he hm h21
    (by rw [CoreLean.WalkLocal.dirichletBlockRate_congr hSL, r1_congrL hSL]; exact hre) hD RW hRW hcw
  obtain rfl : ω = (cubeWalk hD RW 2 hRW) := funext fun q => RWalk.ext_cubes (hcω q)
  refine ⟨_, (hf.src_in.mono_rate (fun U f y => sourceKind_nonneg U f y) ?_).mono_const ?_⟩
  · rw [thetaC_congrL hSL]
    exact hδ
  · rw [← nZR2f_congr N hSL]
    exact zR2_const N S

theorem nfRho (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (R₀ : SeqDom) :
    ∃ m₀ : ℕ, ∃ c n : ℝ, 0 < c ∧ 0 ≤ n ∧
      ∀ S : SeqDom, S.L = R₀.L → hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ c → δ ≤ thetaC R₀ N / 4 →
      (R₀.toContSeq).r1 1 (dirichletBlockRate R₀ N) ≤ ((S.L ^ e : ℕ) : ℝ) →
      4 * (Real.log S.L / ((S.L ^ e : ℕ) : ℝ)) ≤ thetaC R₀ N / 8 →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
        IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (n / (S.L : ℝ) ^ S.mM) 0 δ (cubeWalk hD RW 0 (Nat.zero_le _)) b
          (fun q Φ => (PB S N).comp (oneCubeT (hD := hD) (fun q _ U => gwRho1 hG hM hR hme heM hD U q) q.1 Φ)) := by
  obtain ⟨m₀, -, c, hc, hU⟩ := gwRho1_family_U G hGc hG hconn h₀ hh₀
  refine ⟨m₀, c, nRhof N R₀, hc, ?_, ?_⟩
  · have := thetaC_pos R₀ N
    have := c1_nonneg (S := R₀) 1 (dirichletBlockRate R₀ N)
    have : 0 ≤ max 0 (scalarValueCoeff R₀ N (dsf0 R₀)) := le_max_left _ _
    have : 0 < xiC N := by unfold xiC; positivity
    unfold nRhof
    positivity
  intro S hSL hSh hM3 hRM hnn hM hR e m' hme heM he hm h21 ΩD hD hWD RW hRW cw δ hcw hδ hre hlog
  obtain ⟨ω, hcω, hf, -⟩ := hU S hSh hRM hnn hM hR hme heM he hm h21
    (by rw [CoreLean.WalkLocal.dirichletBlockRate_congr hSL, r1_congrL hSL]; exact hre) (by rw [thetaC_congrL hSL]; exact hlog) hD RW (le_refl c)
  obtain rfl : ω = (cubeWalk hD RW 0 (Nat.zero_le _)) := funext fun q => RWalk.ext_cubes (hcω q)
  refine ⟨_, (famC_src hf hcw ?_).mono_const ?_⟩
  · rw [thetaC_congrL hSL]
    exact hδ
  · rw [← nRhof_congr N hSL]
    exact rho_const N S

end WalkFamilies
end CoreLean

end
