/-
`thm:small-field` for a wide Dirichlet domain with the configuration given near the domain only (BALABAN_CORE.tex,
`def:dirichlet-domain` and the paragraph after `lem:wide-domain`): the operators with a Dirichlet domain `Ω_D` are formed
from the values of the configuration on the bonds whose first end lies within the `ℓ^∞`-distance `1` of `Ω_D` (the set
`nearD Ω_D`; this contains the bonds with an end in `Ω_D` and the plaquettes through the bonds of `Ω_D`, which the
Hessian reads), and the bounds of the field are required on these bonds only (the sites of `Ω_D` and their
neighbours). The operators at a field `X` are those at its truncation `truncD Ω_D X`, equal to `X` on these bonds and
to `0` on the others; by `SFLocalityOps` they are also those at `X` itself. The bounds are `RegFieldOn Ω_D X α₁`, the
bounds of `RegField` on these bonds. Since `Ω_1 ⊂ Ω_D`, the bonds of `Ω_i`, `i ≥ 1`, start in `Ω_D`, and at `i = 0`
the bound of the differences is that of the values; so the truncation satisfies `RegField` with the same constant
(`regField_truncD`), and the theorems of `SFAssemblyDir` apply to it.

* `nearD`, `truncD`, `RegFieldOn`, `regField_truncD`, `truncD_lieC`, `truncD_lie`, `WideDom`, `WideDom.hwide`;
* the theorems `*_sfL`.
-/
import CoreLean.SFAssemblyDir
import CoreLean.CubicNorms

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open AverageHolo AxialReference AxialStraightLattice BlockPaths Blocks BoxGeometry CompressedInverse ConcretePairing InteriorSchauder LatticeKappa LatticePaths Lattices LocalLaplacian MeanTransports MultiscaleAverages NormedSpace PartitionUnity RegularAverages RelativeAverage SFAnalytic SFBox SFBox.SeqDomBox SFLocal SeqDom SequenceIndex SequenceOperators SmallFieldBlocks SmallFieldCoercivity SmallFieldDecay StraightExtension Transports

variable {N : ℕ}

/-- The sites within the `ℓ^∞`-distance `1` of `Ω_D`. -/
def nearD (S : SeqDom) (ΩD : Set (Site (SequenceAverages.N0 S))) : Set (Site (SequenceAverages.N0 S)) :=
  {x | ∃ y ∈ ΩD, Blocks.dinf x y ≤ 1}

lemma mem_nearD_of_mem {S : SeqDom} {ΩD : Set (Site (SequenceAverages.N0 S))} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ ΩD) : x ∈ nearD S ΩD := ⟨x, hx, by rw [dinf_self'']; omega⟩

open Classical in
/-- **The truncation of a field to the bonds whose first end lies within the distance `1` of `Ω_D`**. -/
def truncD (S : SeqDom) (ΩD : Set (Site (SequenceAverages.N0 S)))
    (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ :=
  fun μ x => if x ∈ nearD S ΩD then X μ x else 0

/-- **The bounds of the field on the bonds whose first end lies within the distance `1` of `Ω_D`**: those of
`RegField` for these bonds. -/
structure RegFieldOn (S : SeqDom) (ΩD : Set (Site (SequenceAverages.N0 S)))
    (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ) : Prop where
  hA : ∀ i x μ, x ∈ nearD S ΩD → S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
    ‖X μ x‖ ≤ α₁ * ((S.L : ℝ) ^ i)⁻¹
  hdA : ∀ i x μ ν, x ∈ nearD S ΩD → x + unit _ ν ∈ nearD S ΩD →
    S.ef x ∈ S.Ω i → S.ef (x + unit _ ν) ∈ S.Ω i →
    ‖X μ (x + unit _ ν) - X μ x‖ ≤ α₁ * ((S.L : ℝ) ^ (2 * i))⁻¹

lemma truncD_of_mem {S : SeqDom} {ΩD : Set (Site (SequenceAverages.N0 S))}
    {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (h : x ∈ nearD S ΩD) : truncD S ΩD X μ x = X μ x := by
  simp only [truncD]; exact if_pos h

lemma truncD_of_not_mem {S : SeqDom} {ΩD : Set (Site (SequenceAverages.N0 S))}
    {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (h : x ∉ nearD S ΩD) : truncD S ΩD X μ x = 0 := by
  simp only [truncD]; exact if_neg h

/-- **The truncation satisfies `RegField`** with the same constant when `Ω_1 ⊂ Ω_D`. -/
lemma regField_truncD {S : SeqDom} {ΩD : Set (Site (SequenceAverages.N0 S))}
    {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
    (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩD) (H : RegFieldOn S ΩD X α₁) (hα0 : 0 ≤ α₁) :
    RegField S (truncD S ΩD X) α₁ := by
  have hΩ0 : ∀ y : Site (SequenceAverages.N0 S), S.ef y ∈ S.Ω 0 := fun y => by rw [S.Ω_zero]; trivial
  have hD' : ∀ i x, 1 ≤ i → S.ef x ∈ S.Ω i → x ∈ nearD S ΩD := fun i x hi hx =>
    mem_nearD_of_mem (hD x (S.Ω_anti hi hx))
  refine ⟨fun i x μ hx hx' => ?_, fun i x μ ν hx hx' => ?_⟩
  · by_cases h : x ∈ nearD S ΩD
    · rw [truncD_of_mem h]; exact H.hA i x μ h hx hx'
    · rw [truncD_of_not_mem h, norm_zero]; positivity
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · -- at `i = 0` the bound of a difference with a truncated bond is that of the other value
      simp only [pow_zero, mul_zero, _root_.inv_one, mul_one]
      by_cases h1 : x ∈ nearD S ΩD <;> by_cases h2 : x + unit _ ν ∈ nearD S ΩD
      · rw [truncD_of_mem h1, truncD_of_mem h2]
        simpa using H.hdA 0 x μ ν h1 h2 hx hx'
      · rw [truncD_of_mem h1, truncD_of_not_mem h2, zero_sub, norm_neg]
        simpa using H.hA 0 x μ h1 (hΩ0 _) (hΩ0 _)
      · rw [truncD_of_not_mem h1, truncD_of_mem h2, sub_zero]
        simpa using H.hA 0 (x + unit _ ν) μ h2 (hΩ0 _) (hΩ0 _)
      · rw [truncD_of_not_mem h1, truncD_of_not_mem h2, sub_zero, norm_zero]; exact hα0
    · -- at `i ≥ 1` both bonds start in `Ω_i ⊂ Ω_1 ⊂ Ω_D`
      have h1 := hD' i x hi hx
      have h2 := hD' i _ hi hx'
      rw [truncD_of_mem h1, truncD_of_mem h2]
      exact H.hdA i x μ ν h1 h2 hx hx'

lemma truncD_lieC {S : SeqDom} {G : GaugeGroup N} {ΩD : Set (Site (SequenceAverages.N0 S))}
    {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ μ x, X μ x ∈ G.lieC) :
    ∀ μ x, truncD S ΩD X μ x ∈ G.lieC := fun μ x => by
  by_cases h : x ∈ nearD S ΩD
  · rw [truncD_of_mem h]; exact hX μ x
  · rw [truncD_of_not_mem h]; exact AverageHolo.lie_subset_lieC' G.zero_mem_lie

lemma truncD_lie {S : SeqDom} {G : GaugeGroup N} {ΩD : Set (Site (SequenceAverages.N0 S))}
    {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ μ x, X μ x ∈ G.lie) :
    ∀ μ x, truncD S ΩD X μ x ∈ G.lie := fun μ x => by
  by_cases h : x ∈ nearD S ΩD
  · rw [truncD_of_mem h]; exact hX μ x
  · rw [truncD_of_not_mem h]; exact G.zero_mem_lie

/-- **A wide Dirichlet domain** (`def:dirichlet-domain`(iii)) in the units `a₀ = 1`: it contains every site at an
`ℓ^∞`-distance of at most `5a₁ = 5L` from `Ω_1` (the torus is wide). -/
def WideDom (S : SeqDom) (ΩD : Set (Site (SequenceAverages.N0 S))) : Prop :=
  ∀ x y : Site (SequenceAverages.N0 S), S.ef y ∈ S.Ω 1 → Blocks.dinf x y ≤ 5 * S.L → x ∈ ΩD

/-- A wide domain satisfies the hypothesis `Ω_1 ⊂ Ω_D⁻` of the theorems: a site of `Ω_1` and its forward neighbours
are at the distances `0` and `1 ≤ 5L` from `Ω_1`. -/
lemma WideDom.hwide {S : SeqDom} {ΩD : Set (Site (SequenceAverages.N0 S))} (hW : WideDom S ΩD) :
    ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD := fun x hx =>
  ⟨hW x x hx (by rw [dinf_self'']; omega),
    fun μ => hW _ x hx ((dinf_add_unit x μ).trans (by have := S.three_le_L; omega))⟩

set_option maxHeartbeats 6400000 in
/-- `DeltaA_Gs_pos_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`DeltaA_Gs_pos_sfD` at `truncD Ω_D X`). -/
theorem DeltaA_Gs_pos_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        (∀ μ x, (truncD S ΩD X) μ x ∈ G.lie) → ∀ J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ), (∀ μ x, J μ x ∈ G.lie) → SequenceOperators.piF1 hG ΩD J = J → J ≠ 0 → ((pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') J) J).im = 0 ∧ 0 < (pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') J) J).re) ∧ (∀ μ x, GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') J μ x ∈ G.lie) ∧ ((pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') J) J).im = 0 ∧ 0 < (pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') J) J).re) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := DeltaA_Gs_pos_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `DeltaA_analyticAt_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`DeltaA_analyticAt_sfD` at `truncD Ω_D X`). -/
theorem DeltaA_analyticAt_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ (A : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)), AnalyticAt ℂ (fun X' => DeltaAD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X') 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') A) (truncD S ΩD X) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := DeltaA_analyticAt_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `DeltaP_pos_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`DeltaP_pos_sfD` at `truncD Ω_D X`). -/
theorem DeltaP_pos_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ (hXr : ∀ μ x, (truncD S ΩD X) μ x ∈ G.lie) (lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ x, lam x ∈ G.lie) → lam ≠ 0 → (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ)) (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) lam).im = 0 ∧ 0 < (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ)) (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 lam) lam).re := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := DeltaP_pos_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_Dbw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_Dbw_sfD` at `truncD Ω_D X`). -/
theorem Gp_Dbw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) (ν : Fin 4), hs (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) x) ≤ SequenceAverages.a0 S * (2 * S.L * Real.exp (7 / 8 * (dsf0 S) * (S.L + 4)) * Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Λ)) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_Dbw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_Dstar_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_Dstar_sfD` at `truncD Ω_D X`). -/
theorem Gp_Dstar_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ μ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Λ), hs (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) lam) x) ≤ SequenceAverages.a0 S * (Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Λ)) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_Dstar_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_analyticAt_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_analyticAt_sfD` at `truncD Ω_D X`). -/
theorem Gp_analyticAt_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ (f : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)), AnalyticAt ℂ (fun X' => SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X') 1 ΩD f) (truncD S ΩD X) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_analyticAt_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_grad_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_grad_sfD` at `truncD Ω_D X`). -/
theorem Gp_grad_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {f : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ μ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → f μ x' = 0) (hbd : ∀ μ x', hs (f μ x') ≤ Λ), hs (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) μ (f μ) z) x) ≤ SequenceAverages.a0 S * (8 * Real.exp (7 / 8 * (dsf0 S) * (S.L + 2)) * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Λ)) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_grad_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_gradient_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_gradient_sfD` at `truncD Ω_D X`). -/
theorem Gp_gradient_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) (ν : Fin 4), hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) x) ≤ SequenceAverages.a0 S * (Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Λ)) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_gradient_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_Dbw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_holder_Dbw_sfD` at `truncD Ω_D X`). -/
theorem Gp_holder_Dbw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {F : ℝ} (hF : 0 ≤ F) (hsupp : ∀ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ F) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) x) ≤ SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Khb S N (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (16 * (S.L : ℝ) ^ 4 * Csc S N) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * F))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_holder_Dbw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_Dstar_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_holder_Dstar_sfD` at `truncD Ω_D X`). -/
theorem Gp_holder_Dstar_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ : ℝ} (hΓ : 0 ≤ Γ) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) lam) x) ≤ SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kv S N (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β * (16 * (S.L : ℝ) ^ 3 * Csc S N) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * Γ))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_holder_Dstar_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_fw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_holder_fw_sfD` at `truncD Ω_D X`). -/
theorem Gp_holder_fw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ : ℝ} (hΓ : 0 ≤ Γ) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) μ (lam μ)) x) ≤ Ncb S * (SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kv S N (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) β * (16 * (S.L : ℝ) ^ 3 * Csc S N) * (S.L : ℝ) ^ (S.toDomSeq).sc y * (Real.exp (7 / 8 * (dsf0 S) * (8 * (S.L : ℝ) ^ 2 + S.L + 4)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y'))) * (2 * Γ))))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_holder_fw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_grad_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_holder_grad_sfD` at `truncD Ω_D X`). -/
theorem Gp_holder_grad_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {F : ℝ} (hF : 0 ≤ F) (hsupp : ∀ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ F) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) x) ≤ SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kh S N (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (16 * (S.L : ℝ) ^ 4 * Csc S N) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * F))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_holder_grad_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_second_bw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_holder_second_bw_sfD` at `truncD Ω_D X`). -/
theorem Gp_holder_second_bw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) lam)) x) ≤ (2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (K2h S N (dsf0 S) α₁ β * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * (Λm + Γ))))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_holder_second_bw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_second_bwfw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_holder_second_bwfw_sfD` at `truncD Ω_D X`). -/
theorem Gp_holder_second_bwfw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) μ (lam μ) z)) x) ≤ NW S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (K2h S N (dsf0 S) α₁ β * (Real.exp (7 / 8 * (dsf0 S) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ)))))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_holder_second_bwfw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_second_fw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_holder_second_fw_sfD` at `truncD Ω_D X`). -/
theorem Gp_holder_second_fw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) μ (lam μ) z)) x) ≤ NW S * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (K2h S N (dsf0 S) α₁ β * (Real.exp (7 / 8 * (dsf0 S) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_holder_second_fw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_holder_second_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_holder_second_sfD` at `truncD Ω_D X`). -/
theorem Gp_holder_second_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi) (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) (ν : Fin 4), Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) lam)) x) ≤ N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (K2h S N (dsf0 S) α₁ β * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * (Λm + Γ)))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_holder_second_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_bw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_l2_bw_sfD` at `truncD Ω_D X`). -/
theorem Gp_l2_bw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x = 0) {lam' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls' : ∀ μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam' μ x = 0), √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) x)) ≤ SequenceAverages.a0 S * (12 * S.L * (Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh) * (Csc S N * Real.exp (2 * (dsf0 S)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, hs2 (lam x))))) ∧ √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) lam')) x)) ≤ 12 * S.L * (Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh) * (Csc S N * Real.exp (2 * (dsf0 S)) * √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_l2_bw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_dual_bwfw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_l2_dual_bwfw_sfD` at `truncD Ω_D X`). -/
theorem Gp_l2_dual_bwfw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam κ ν x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (lam κ ν))) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_l2_dual_bwfw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_dual_fwbw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_l2_dual_fwbw_sfD` at `truncD Ω_D X`). -/
theorem Gp_l2_dual_fwbw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam κ ν x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (lam κ ν))) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_l2_dual_fwbw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_dual_fwfw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_l2_dual_fwfw_sfD` at `truncD Ω_D X`). -/
theorem Gp_l2_dual_fwfw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam κ ν x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (lam κ ν))) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_l2_dual_fwfw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_dual_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_l2_dual_sfD` at `truncD Ω_D X`). -/
theorem Gp_l2_dual_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ κ ν x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam κ ν x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (lam κ ν))) x)) ≤ Hh * (K2L S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (lam κ ν x))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_l2_dual_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_fw_bw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_l2_fw_bw_sfD` at `truncD Ω_D X`). -/
theorem Gp_l2_fw_bw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam μ x = 0), √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) μ (lam μ))) x)) ≤ 8 * (12 * S.L * (Real.exp (2 * (dsf0 S)) * (Real.exp ((dsf0 S) * (S.L + 2)) * Real.exp (-((dsf0 S) * S.dF y y'))) * Hh) * (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 (lam μ x)))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_l2_fw_bw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_fw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_l2_fw_sfD` at `truncD Ω_D X`). -/
theorem Gp_l2_fw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam μ x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) μ (lam μ)) x)) ≤ SequenceAverages.a0 S * (8 * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * (dsf0 S)) * (Real.exp ((dsf0 S) * (S.L + 2)) * Real.exp (-((dsf0 S) * S.dF y y'))) * Hh * (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 (lam μ x))))) ∧ √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) μ (lam μ))) x)) ≤ 8 * (3 * S.L * (Real.exp (2 * (dsf0 S)) * (Real.exp ((dsf0 S) * (S.L + 2)) * Real.exp (-((dsf0 S) * S.dF y y'))) * Hh) * (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 (lam μ x)))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_l2_fw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_second_bw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_l2_second_bw_sfD` at `truncD Ω_D X`). -/
theorem Gp_l2_second_bw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x = 0), (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam)) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, hs2 (lam x)))) ∧ (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam)) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, hs2 (lam x)))) ∧ (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam)) x)) ≤ Hh * (K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, hs2 (lam x)))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_l2_second_bw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_second_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_l2_second_sfD` at `truncD Ω_D X`). -/
theorem Gp_l2_second_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x = 0), √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam)) x)) ≤ Hh * (K2L S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * √(∑ x, hs2 (lam x))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_l2_second_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_l2_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_l2_sfD` at `truncD Ω_D X`). -/
theorem Gp_l2_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh) (hhs : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x = 0) {lam' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (hls' : ∀ μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam' μ x = 0), √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam x)) ≤ SequenceAverages.a0 S ^ 2 * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh * (Csc S N * Real.exp (2 * (dsf0 S)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, hs2 (lam x))))) ∧ √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) x)) ≤ SequenceAverages.a0 S * (3 * S.L * (Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh) * (Csc S N * Real.exp (2 * (dsf0 S)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, hs2 (lam x))))) ∧ √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) lam') x)) ≤ SequenceAverages.a0 S * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh * (Csc S N * Real.exp (2 * (dsf0 S)) * √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x)))) ∧ √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) lam')) x)) ≤ 3 * S.L * (Real.exp (2 * (dsf0 S)) * Real.exp (-((dsf0 S) * S.dF y y')) * Hh) * (Csc S N * Real.exp (2 * (dsf0 S)) * √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_l2_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_lap_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_lap_sfD` at `truncD Ω_D X`). -/
theorem Gp_lap_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) (hxD : x ∈ ΩD) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ), hs (Lap (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) x) ≤ CDel S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * Λ := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_lap_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_pos_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_pos_sfD` at `truncD Ω_D X`). -/
theorem Gp_pos_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ (hXr : ∀ μ x, (truncD S ΩD X) μ x ∈ G.lie) (lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ x, lam x ∈ G.lie) → piD ΩD lam = lam → lam ≠ 0 → (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ)) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) lam).im = 0 ∧ 0 < (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ)) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam) lam).re := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_pos_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_second_bw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_second_bw_sfD` at `truncD Ω_D X`). -/
theorem Gp_second_bw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ} (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ν : Fin 4), hs (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) lam)) x) ≤ 2 * Real.exp (7 / 8 * (dsf0 S) * (S.L + 4)) * (SFBHyp.C2nd S N 1 (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (Λm + Gb)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_second_bw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_second_bwfw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_second_bwfw_sfD` at `truncD Ω_D X`). -/
theorem Gp_second_bwfw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ} (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ν : Fin 4), hs (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) μ (lam μ) z)) x) ≤ 2 * Real.exp (7 / 8 * (dsf0 S) * (S.L + 4)) * (NW S * SFBHyp.C2nd S N 1 (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * Real.exp (7 / 8 * (dsf0 S) * (16 * (S.L : ℝ) ^ 2 + S.L)) * (Lw S α₁ Gb Λm + 2 * Gb)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_second_bwfw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_second_fw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_second_fw_sfD` at `truncD Ω_D X`). -/
theorem Gp_second_fw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ} (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ν : Fin 4), hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) μ (lam μ) z)) x) ≤ NW S * (SFBHyp.C2nd S N 1 (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (Real.exp (7 / 8 * (dsf0 S) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y'))) * (Lw S α₁ Gb Λm + 2 * Gb)) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_second_fw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_second_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_second_sfD` at `truncD Ω_D X`). -/
theorem Gp_second_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ} (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hsupp : ∀ μ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb) (hmod : ∀ μ (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) (ν : Fin 4), hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) lam)) x) ≤ SFBHyp.C2nd S N 1 (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * (Λm + Gb) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_second_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gp_values_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gp_values_sfD` at `truncD Ω_D X`). -/
theorem Gp_values_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) {lam : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ), hs (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD lam x) ≤ (SequenceAverages.a0 S) ^ 2 * (Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * (dsf0 S) * S.dF y y')) * ((S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) * Λ)) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gp_values_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_analyticAt_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_analyticAt_sfD` at `truncD Ω_D X`). -/
theorem Gs_analyticAt_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ), AnalyticAt ℂ (fun X' => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X') 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') J) (truncD S ΩD X) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Gs_analyticAt_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_bounds_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_bounds_sfD` at `truncD Ω_D X`). -/
theorem Gs_bounds_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        (∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F Γ : ℝ}, 0 ≤ F → 0 ≤ Γ → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → √(nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S (truncD S ΩD X) K) k z) ≤ SequenceAverages.a0 S ^ 2 * (Cv S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * ((S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) * F + (S.L : ℝ) ^ (S.toDomSeq).sc y * Γ))) ∧ (∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F : ℝ}, 0 ≤ F → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ ν : Fin 4, √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S (truncD S ΩD X) 0) k) z) ≤ SequenceAverages.a0 S * (Cg S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * F + 0))) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_bounds_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_fw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_fw_sfD` at `truncD Ω_D X`). -/
theorem Gs_fw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ ν k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K ν k x = 0) → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → (√(∑ x, h x ^ 2 * nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX (truncD S ΩD X)) ν (K ν μ) z) k x) ≤ SequenceAverages.a0 S ^ 2 * (8 * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * (dsf1 S N)) * (Real.exp ((dsf1 S N) * (S.L + 2)) * Real.exp (-((dsf1 S N) * S.dF y y'))) * Hh * (4 * CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) ∧ (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX (truncD S ΩD X)) μ (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX (truncD S ΩD X)) ν (K ν μ) z) k) x) ≤ SequenceAverages.a0 S ^ 2 * (8 * (3 * S.L * (Real.exp (2 * (dsf1 S N)) * (Real.exp ((dsf1 S N) * (S.L + 2)) * Real.exp (-((dsf1 S N) * S.dF y y'))) * Hh) * (4 * CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) ∧ (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX (truncD S ΩD X)) μ (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX (truncD S ΩD X)) ν (K ν μ) z) k) x) ≤ SequenceAverages.a0 S ^ 2 * (8 * (12 * S.L * (Real.exp (2 * (dsf1 S N)) * (Real.exp ((dsf1 S N) * (S.L + 2)) * Real.exp (-((dsf1 S N) * S.dF y y'))) * Hh) * (4 * CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_fw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_Dbw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_holder_Dbw_sfD` at `truncD Ω_D X`). -/
theorem Gs_holder_Dbw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F : ℝ}, 0 ≤ F → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S (truncD S ΩD X) 0) k0) x) ≤ SequenceAverages.a0 S * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Khb S N (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (16 * (S.L : ℝ) ^ 4 * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * F)))) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_holder_Dbw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_fw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_holder_fw_sfD` at `truncD Ω_D X`). -/
theorem Gs_holder_fw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ : ℝ}, 0 ≤ Γ → (∀ ν k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K ν k x = 0) → (∀ ν x, nsq (fun k => K ν k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX (truncD S ΩD X)) ν (K ν μ) z) k0 x) ≤ Ncb S * (SequenceAverages.a0 S ^ 2 * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kv S N (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) β * (16 * (S.L : ℝ) ^ 3 * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)))) * (S.L : ℝ) ^ (S.toDomSeq).sc y * (Real.exp (7 / 8 * (dsf1 S N) * (8 * (S.L : ℝ) ^ 2 + S.L + 4)) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y'))) * (2 * Γ))))) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_holder_fw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_second_bw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_holder_second_bw_sfD` at `truncD Ω_D X`). -/
theorem Gs_holder_second_bw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (0 + DsU S (truncD S ΩD X) K) k0) x) ≤ SequenceAverages.a0 S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Real.sqrt N * (K2g S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * (Λm + Γ)))))) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_holder_second_bw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_second_bwfw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_holder_second_bwfw_sfD` at `truncD Ω_D X`). -/
theorem Gs_holder_second_bwfw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX (truncD S ΩD X)) ν (K ν μ) z) k0) x) ≤ NW S * (SequenceAverages.a0 S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * ((((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Real.sqrt N * (K2g S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * (dsf1 S N) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ)))))))) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_holder_second_bwfw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_second_fw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_holder_second_fw_sfD` at `truncD Ω_D X`). -/
theorem Gs_holder_second_fw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX (truncD S ΩD X)) ν (K ν μ) z) k0) x) ≤ NW S * (SequenceAverages.a0 S * ((((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Real.sqrt N * (K2g S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * (dsf1 S N) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))))))) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_holder_second_fw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_holder_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_holder_sfD` at `truncD Ω_D X`). -/
theorem Gs_holder_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        (∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F : ℝ}, 0 ≤ F → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S (truncD S ΩD X) 0) k0) x) ≤ SequenceAverages.a0 S * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kh S N (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (16 * (S.L : ℝ) ^ 4 * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * F))))) ∧ (∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ : ℝ}, 0 ≤ Γ → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (0 + DsU S (truncD S ΩD X) K) k0 x) ≤ SequenceAverages.a0 S ^ 2 * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Kv S N (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) β * (16 * (S.L : ℝ) ^ 3 * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)))) * (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * Γ)))) ∧ (∀ {y y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → ∀ {β : ℝ}, 0 < β → β < 1 → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ (k0 ν : Fin 4), ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi → (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) → (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β) → Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (0 + DsU S (truncD S ΩD X) K) k0) x) ≤ SequenceAverages.a0 S * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β * ((Zβ + Zi) * (Real.sqrt N * (K2g S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * (Λm + Γ)))))) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_holder_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_interchange_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_interchange_sfD` at `truncD Ω_D X`). -/
theorem Gs_interchange_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        (∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F : ℝ}, 0 ≤ F → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ ν : Fin 4, √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S (truncD S ΩD X) 0) k) z) ≤ SequenceAverages.a0 S * (2 * S.L * Real.exp (7 / 8 * (dsf1 S N) * (S.L + 4)) * Cg S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * F))) ∧ (∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ : ℝ}, 0 ≤ Γ → (∀ ν k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K ν k x = 0) → (∀ ν x, nsq (fun k => K ν k x) ≤ Γ ^ 2) → √(nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ x => ∑ ν, Dfw 1 (cfgX (truncD S ΩD X)) ν (K ν μ) x) k z) ≤ SequenceAverages.a0 S ^ 2 * (8 * Real.exp (7 / 8 * (dsf1 S N) * (S.L + 2)) * Cv S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Γ))) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_interchange_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_bw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_l2_bw_sfD` at `truncD Ω_D X`). -/
theorem Gs_l2_bw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → J k x = 0) → (∀ μ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K μ k x = 0) → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S (truncD S ΩD X) K) k) x) ≤ SequenceAverages.a0 S ^ 2 * (12 * S.L * (Real.exp (2 * (dsf1 S N)) * Real.exp (-((dsf1 S N) * S.dF y y')) * Hh) * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * Real.exp (2 * (dsf1 S N)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, nsq fun k => J k x) + √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_bw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_dual_bwfw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_l2_dual_bwfw_sfD` at `truncD Ω_D X`). -/
theorem Gs_l2_dual_bwfw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ κ ν μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K κ ν μ x = 0) → √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (K κ ν μ))) μ x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_dual_bwfw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_dual_fwbw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_l2_dual_fwbw_sfD` at `truncD Ω_D X`). -/
theorem Gs_l2_dual_fwbw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ κ ν μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K κ ν μ x = 0) → √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (K κ ν μ))) μ x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_dual_fwbw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_dual_fwfw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_l2_dual_fwfw_sfD` at `truncD Ω_D X`). -/
theorem Gs_l2_dual_fwfw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ κ ν μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K κ ν μ x = 0) → √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (K κ ν μ))) μ x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_dual_fwfw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_dual_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_l2_dual_sfD` at `truncD Ω_D X`). -/
theorem Gs_l2_dual_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ κ ν μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K κ ν μ x = 0) → √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (K κ ν μ))) μ x) ≤ Hh * (K2L S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_dual_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_second_bw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_l2_second_bw_sfD` at `truncD Ω_D X`). -/
theorem Gs_l2_second_bw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → J k x = 0) → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S (truncD S ΩD X) 0) k)) x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, nsq fun k => J k x))) ∧ (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S (truncD S ΩD X) 0) k)) x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, nsq fun k => J k x))) ∧ (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S (truncD S ΩD X) 0) k)) x) ≤ Hh * (K2Lb S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, nsq fun k => J k x))) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_second_bw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_second_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_l2_second_sfD` at `truncD Ω_D X`). -/
theorem Gs_l2_second_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → J k x = 0) → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) κ (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S (truncD S ΩD X) 0) k)) x) ≤ Hh * (K2L S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * √(∑ x, nsq fun k => J k x)) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_second_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_l2_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_l2_sfD` at `truncD Ω_D X`). -/
theorem Gs_l2_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)}, (∀ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → J k x = 0) → (∀ μ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → K μ k x = 0) → ∀ {h : Site (SequenceAverages.N0 S) → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y) y → h x = 0) → (∀ x, |h x| ≤ Hh) → √(∑ x, h x ^ 2 * nsq fun k => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S (truncD S ΩD X) K) k x) ≤ SequenceAverages.a0 S ^ 2 * ((S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * (dsf1 S N)) * Real.exp (-((dsf1 S N) * S.dF y y')) * Hh * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * Real.exp (2 * (dsf1 S N)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, nsq fun k => J k x) + √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) ∧ √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S (truncD S ΩD X) K) k) x) ≤ SequenceAverages.a0 S ^ 2 * (3 * S.L * (Real.exp (2 * (dsf1 S N)) * Real.exp (-((dsf1 S N) * S.dF y y')) * Hh) * (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) * Real.exp (2 * (dsf1 S N)) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * √(∑ x, nsq fun k => J k x) + √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_l2_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_lap_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_lap_sfD` at `truncD Ω_D X`). -/
theorem Gs_lap_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → z ∈ ΩDm S ΩD → ∀ {J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {F : ℝ}, 0 ≤ F → (∀ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → √(nsq fun k => Lap (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (J + DsU S (truncD S ΩD X) 0) k) z) ≤ CDel S (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N)) + 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 + 6912 * N * (S.L : ℝ) ^ 2) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) * (F + ((S.L : ℝ) ^ (S.toDomSeq).sc y)⁻¹ * 0) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_lap_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_second_bw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_second_bw_sfD` at `truncD Ω_D X`). -/
theorem Gs_second_bw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ ν : Fin 4, √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (0 + DsU S (truncD S ΩD X) K) k) z) ≤ 2 * Real.exp (7 / 8 * (dsf1 S N) * (S.L + 4)) * (SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Λm + Γ))) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_second_bw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_second_bwfw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_second_bwfw_sfD` at `truncD Ω_D X`). -/
theorem Gs_second_bwfw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ ν : Fin 4, √(nsq fun k => Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX (truncD S ΩD X)) ν (K ν μ) z) k) z) ≤ 2 * Real.exp (7 / 8 * (dsf1 S N) * (S.L + 4)) * (NW S * (SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * Real.exp (7 / 8 * (dsf1 S N) * (16 * (S.L : ℝ) ^ 2 + S.L)) * (Lw S α₁ Γ Λm + 2 * Γ)))) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y')) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_second_bwfw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Gs_second_fw_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Gs_second_fw_sfD` at `truncD Ω_D X`). -/
theorem Gs_second_fw_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ, ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ {y y' z : Site (SequenceAverages.N0 S)}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y → ∀ {K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 → (∀ μ k x, (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) → (∀ μ k (a b : Site (SequenceAverages.N0 S)), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' → hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y') ^ β) → ∀ ν : Fin 4, √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (fun μ z => ∑ ν, Dfw 1 (cfgX (truncD S ΩD X)) ν (K ν μ) z) k) z) ≤ NW S * (SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 (dsf1 S N) (CsV S N (dsf0 S) α₁ (cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) Cₜ Koₜ (dsf1 S N))) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (Real.exp (7 / 8 * (dsf1 S N) * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * (dsf1 S N) * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))) := by
  obtain ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, hT⟩ := Gs_second_fw_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, KoW, CW', Koₜ, Cₜ, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Mop_pos_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Mop_pos_sfD` at `truncD Ω_D X`). -/
theorem Mop_pos_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ (hXr : ∀ μ x, (truncD S ΩD X) μ x ∈ G.lie) (μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ), (∀ b, μ b ∈ G.lie) → piB S hG ΩD μ = μ → μ ≠ 0 → (SequenceIndex.pairB S N (Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))) μ) μ).im = 0 ∧ 0 < (SequenceIndex.pairB S N (Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))) μ) μ).re := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Mop_pos_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `PR_analyticAt_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`PR_analyticAt_sfD` at `truncD Ω_D X`). -/
theorem PR_analyticAt_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        (∀ (μ : SequenceIndex.BPt S → (Matrix (Fin N) (Fin N) ℂ)) b, AnalyticAt ℂ (fun X' => CompressedInverse.cinv (piB S hG ΩD) (Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X') 1 ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X')) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X'))) μ b) (truncD S ΩD X)) ∧ (∀ (f : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)) z, AnalyticAt ℂ (fun X' => PsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X') 1 ΩD f z) (truncD S ΩD X)) ∧ (∀ (f : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)) z, AnalyticAt ℂ (fun X' => RsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX X') 1 ΩD f z) (truncD S ΩD X)) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := PR_analyticAt_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Ps_Dstar_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Ps_Dstar_sfD` at `truncD Ω_D X`). -/
theorem Ps_Dstar_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ (ν : Fin 4) (h : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (x : Site (SequenceAverages.N0 S)), hs (PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) h) x) ≤ (SequenceAverages.a0 S)⁻¹ * (ScalarHyp.CPg S N (dsf0 S) α₁ * ∑ x', ((S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x'))⁻¹ * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc (bc S.toDomSeq x')))⁻¹ * Real.exp (-(7 / 32 * thetaB S N (dsf0 S) * S.dF (bc S.toDomSeq x) (bc S.toDomSeq x'))) * ∑ ν : Fin 4, hs (h ν x')) ∧ hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) h)) x) ≤ ((SequenceAverages.a0 S) ^ 2)⁻¹ * (ScalarHyp.CPg S N (dsf0 S) α₁ * ((S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x))⁻¹ * ∑ x', ((S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x'))⁻¹ * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc (bc S.toDomSeq x')))⁻¹ * Real.exp (-(7 / 32 * thetaB S N (dsf0 S) * S.dF (bc S.toDomSeq x) (bc S.toDomSeq x'))) * ∑ μ : Fin 4, hs (h μ x')) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Ps_Dstar_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Ps_gradient_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Ps_gradient_sfD` at `truncD Ω_D X`). -/
theorem Ps_gradient_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ (ν : Fin 4) (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (x : Site (SequenceAverages.N0 S)), hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX (truncD S ΩD X)) ν (PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD f) x) ≤ (SequenceAverages.a0 S)⁻¹ * (ScalarHyp.CPg S N (dsf0 S) α₁ * ((S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x))⁻¹ * ∑ x', ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc (bc S.toDomSeq x')))⁻¹ * Real.exp (-(7 / 32 * thetaB S N (dsf0 S) * S.dF (bc S.toDomSeq x) (bc S.toDomSeq x'))) * hs (f x')) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Ps_gradient_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `Ps_kernel_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`Ps_kernel_sfD` at `truncD Ω_D X`). -/
theorem Ps_kernel_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (x : Site (SequenceAverages.N0 S)), hs (PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD f x) ≤ CPk S N (dsf0 S) * ∑ x', ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc (bc S.toDomSeq x')))⁻¹ * Real.exp (-(7 / 32 * thetaB S N (dsf0 S) * S.dF (bc S.toDomSeq x) (bc S.toDomSeq x'))) * hs (f x') := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := Ps_kernel_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `TU_pos_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`TU_pos_sfD` at `truncD Ω_D X`). -/
theorem TU_pos_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG (truncD S ΩD X) (Wf S (cfgX (truncD S ΩD X))) ΩD (QOpc S (truncD S ΩD X)))) ∧ ((∀ μ x, (truncD S ΩD X) μ x ∈ G.lie) → ∀ J : Fin 4 → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ), (∀ μ x, J μ x ∈ G.lie) → J ≠ 0 → (pair1V S J (TUD S hG (truncD S ΩD X) (Wf S (cfgX (truncD S ΩD X))) ΩD (QOpc S (truncD S ΩD X)) J)).im = 0 ∧ 0 < (pair1V S J (TUD S hG (truncD S ΩD X) (Wf S (cfgX (truncD S ΩD X))) ΩD (QOpc S (truncD S ΩD X)) J)).re) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := TU_pos_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

open scoped Classical in
set_option maxHeartbeats 6400000 in
/-- `blockInv_kernel_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`blockInv_kernel_sfD` at `truncD Ω_D X`). -/
theorem blockInv_kernel_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ (b b' : SequenceIndex.BPt S) (Z : Matrix (Fin N) (Fin N) ℂ), hs (CompressedInverse.cinv (piB S hG ΩD) (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)))) (Pi.single b' Z) b) ≤ ((SequenceAverages.a0 S) ^ 4)⁻¹ * ((((S.L : ℝ) ^ (4 * (S.toDomSeq).sc (ptOfBP S b))) : ℝ)⁻¹ * (2 / ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 * Real.exp (-(min (1 / 64 * (dsf0 S)) (min (1 / 4 * (dsf0 S) / 2) (((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 * (1 / 4 * (dsf0 S)) / (6 * (kappaB S N (dsf0 S) + 1) * ((S.toContSeq).c1 (1 / 2) (1 / 8 * (dsf0 S)) + 1))))) * S.dF (ptOfBP S b) (ptOfBP S b')) * hs Z)) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := blockInv_kernel_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `ops_exist_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`ops_exist_sfD` at `truncD Ω_D X`). -/
theorem ops_exist_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        IsUnit (ckern (SequenceOperators.piF0 hG ΩD) (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1)) ∧ IsUnit (CompressedInverse.ckern (piB S hG ΩD) (Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X))))) ∧ IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (truncD S ΩD X)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := ops_exist_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S ΩD X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc) ΩD hwide

set_option maxHeartbeats 6400000 in
/-- `cov0_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`cov0_sfD` at `truncD Ω_D X`). -/
theorem cov0_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (Ωt : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S Ωt) →
        RegFieldOn S Ωt X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (huG : ∀ x, u x ∈ G.complexified) (hu : ∀ x (Z : (Matrix (Fin N) (Fin N) ℂ)), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖) (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ lam : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ), SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX (truncD S Ωt X)).gauge u) aa ΩD (fun z => Ad (u z) (lam z)) = fun x => Ad (u x) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX (truncD S Ωt X)) aa ΩD lam x)) ∧ (∀ lam : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ), PsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX (truncD S Ωt X)).gauge u) aa ΩD (fun z => Ad (u z) (lam z)) = fun x => Ad (u x) (PsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX (truncD S Ωt X)) aa ΩD lam x)) ∧ (∀ lam : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ), RsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX (truncD S Ωt X)).gauge u) aa ΩD (fun z => Ad (u z) (lam z)) = fun x => Ad (u x) (RsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX (truncD S Ωt X)) aa ΩD lam x)) ∧ (∀ μ : SequenceIndex.BPt S → (Matrix (Fin N) (Fin N) ℂ), blockInvD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX (truncD S Ωt X)).gauge u) aa ΩD (fun y => Ad (SFCov.uB S u y) (μ y)) = fun y => Ad (SFCov.uB S u y) (blockInvD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX (truncD S Ωt X)) aa ΩD μ y)) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := cov0_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ Ωt hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S Ωt X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc)

set_option maxHeartbeats 6400000 in
/-- `cov1_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`cov1_sfD` at `truncD Ω_D X`). -/
theorem cov1_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (Ωt : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S Ωt) →
        RegFieldOn S Ωt X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (huG : ∀ x, u x ∈ G.complexified) (hu : ∀ x (Z : (Matrix (Fin N) (Fin N) ℂ)), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖) (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0), (∀ A : Form1 N (SequenceAverages.N0 S), GsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX (truncD S Ωt X)).gauge u) aa ΩD ha (AdF1 u A) = AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX (truncD S Ωt X)) aa ΩD ha A)) ∧ DeltaAD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX (truncD S Ωt X)).gauge u) aa ΩD ha * SFCov.AdL1 S u = SFCov.AdL1 S u * DeltaAD S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX (truncD S Ωt X)) aa ΩD ha := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := cov1_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ Ωt hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S Ωt X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc)

set_option maxHeartbeats 6400000 in
/-- `cov2_dir` at a small field for a domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`, with the field given on the bonds with an end
in `Ω_D` (`cov2_sfD` at `truncD Ω_D X`). -/
theorem cov2_sfL [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (Ωt : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S Ωt) →
        RegFieldOn S Ωt X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (huG : ∀ x, u x ∈ G.complexified) (hu : ∀ x (Z : (Matrix (Fin N) (Fin N) ℂ)), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖) (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))), SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX (truncD S Ωt X)).gauge u) aa * SFCov.AdL0 S u = SFCov.AdL0 S u * SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX (truncD S Ωt X)) aa ∧ CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX (truncD S Ωt X)).gauge u) aa ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX (truncD S Ωt X)).gauge u)) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) ((cfgX (truncD S Ωt X)).gauge u)) * SFCov.AdLB S u = SFCov.AdLB S u * CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX (truncD S Ωt X)) aa ΩD) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX (truncD S Ωt X))) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : (Matrix (Fin N) (Fin N) ℂ))) (cfgX (truncD S Ωt X))) := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := cov2_sfD G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, fun S hS hm hR X α₁ Ωt hwide hXr hα0 hαa hXc => ?_⟩
  exact hT S hS hm hR (truncD S Ωt X) α₁ (regField_truncD (fun x hx => (hwide x hx).1) hXr hα0) hα0 hαa
    (truncD_lieC hXc)

end SFBounds
end CoreLean

end
