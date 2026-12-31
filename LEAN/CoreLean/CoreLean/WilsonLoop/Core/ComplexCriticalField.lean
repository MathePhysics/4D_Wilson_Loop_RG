module

public import CoreLean.ParamFieldQ
public import CoreLean.RetainedSupportedInnerCurrent
public import CoreLean.WilsonLoop.Core.HolomorphicFamily
public import CoreLean.WilsonLoop.Core.SupportInnerDomain

/-!
# The critical equation at complex data

The current of a critical field vanishes against the forms with averages `0`.  For a holomorphic
family of moves of a gauge field which is critical at the real rows of a polydisc, this holds at
the complex rows (Core, the proof of `lem:complex-minimisers`: the two sides are holomorphic
functions of the data, and it suffices to prove the assertion for data with values in `𝔤`).

The kernel of the averages depends on the configuration.  Upstream's current `Ĵ` near a gauge field
(`retained_supported_background_current_chart`) is holomorphic, it vanishes against the kernel at
every move, and it is the current where the field is critical.

## Main definitions

* `CoreLean.WilsonLoop.ComplexCriticalField`: the critical equation at a complex configuration.

## Main statements

* `CoreLean.WilsonLoop.exists_complexCriticalField_of_real`: the critical equation at the complex
  rows of the polydisc.

## References

* Core `lem:complex-minimisers`, `thm:critical`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators BlockFormDirichlet
  BlockFormDirichlet.LayerBump BlockHolonomies PairConcrete WalkLocal SFBounds ConcretePairing RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Q[" S "," V "]" => Qseq S (fun _ ↦ True) (fun W : Matˣ ↦ LogM (W : Mat)) V

/-- **The critical equation at a complex configuration** `V` (Core, `lem:complex-minimisers`): the
current of `V` vanishes against every form with values in `𝔤^c` whose averages at `V` are `0`. -/
def ComplexCriticalField (S : SeqDom) (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S)) :
    Prop :=
  ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lieC) → Q[S, V] A = 0 →
    pairForm1 (aC S) A (current (aC S) hG V) = 0

/-- **The critical equation is covariant** (Core, `lem:complex-minimisers`, the frame of `W`): it
passes from `V` to the transform `V^u` by a complex gauge transformation `u` with values in `G^c`,
where the averages at the two configurations are covariant. -/
theorem ComplexCriticalField.gauge {S : SeqDom} {hG : G.LieInput}
    {V : Config N (SequenceAverages.N0 S)} (h : ComplexCriticalField S hG V)
    {u : Site (SequenceAverages.N0 S) → Matˣ} (hu : ∀ x, u x ∈ G.complexified)
    (hQ : ∀ (A : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
      Q[S, V.gauge u] (AdF1 u A) c = Ad (SFCov.uC S u c) (Q[S, V] A c)) :
    ComplexCriticalField S hG (V.gauge u) := by
  intro A hA hQA
  obtain ⟨A', hA'⟩ : ∃ A' : Form1 N (SequenceAverages.N0 S), A' = AdF1 (fun x ↦ (u x)⁻¹) A :=
    ⟨_, rfl⟩
  have hAA' : AdF1 u A' = A := by
    rw [hA']
    funext μ x
    change Ad (u x) (Ad (u x)⁻¹ (A μ x)) = A μ x
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  have hmem : ∀ μ x, A' μ x ∈ G.lieC := fun μ x ↦ by
    rw [hA']
    exact GaugeGroup.Ad_mem_lieC hG (inv_mem (hu x)) (hA μ x)
  have hzero : Q[S, V] A' = 0 := by
    funext c
    have hc := hQ A' c
    rw [hAA', hQA] at hc
    have h₀ := congrArg (Ad (SFCov.uC S u c)⁻¹) hc
    rw [← Ad_mul, inv_mul_cancel, Ad_one] at h₀
    rw [← h₀]
    simp [Ad]
  rw [current_gauge (aC S) hG V hu, ← hAA', _root_.CoreLean.WalkFamilies.pairForm1_AdF1_site]
  exact h A' hmem hzero

/-- **The critical equation passes from the real to the complex rows** (Core, the proof of
`lem:complex-minimisers`): there is `c > 0`, depending on `L` and `G` only, such that for a gauge
field `U` with plaquettes of at most `ε(a₀/a_j)²`, `ε ≤ c`, on a support `W`, and a holomorphic
family `φ` of forms with values in `𝔤^c` and a norm of at most `c`, the configurations
`e^{ia₀φ(B)}U` satisfy the critical equation at every complex row `B` of the polydisc, if they are
critical fields at the real ones. -/
theorem exists_complexCriticalField_of_real (hG : G.LieInput) (hGc : IsClosed G.mats) (L : ℕ)
    (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (W : Set (Site (SequenceAverages.N0 S)))
        (U : Config N (SequenceAverages.N0 S)),
      S.IsWide ΩD → LatticeKappa.IsGField G U → CriticalCurrentSupport S W U →
      retainedLayerBonds S ΩD ⊆ retainedLayerBonds S (S.ef '' W) →
      (∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ ΩD → x ∈ W ∧
        ∀ i : Fin 4, x + unit _ i ∈ W ∧ x - unit _ i ∈ W) →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ c →
      (∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j) (ε * (a0 S / sp S.L S.k j) ^ 2)) →
      ∀ {ι : Type} [Fintype ι] (φ : (ι → Mat) → Form1 N (SequenceAverages.N0 S)) (ρ : ℝ),
      AnalyticOnNhd ℂ φ (rowPolydiscC G ι ρ) →
      (∀ B ∈ rowPolydiscC G ι ρ, (∀ μ x, φ B μ x ∈ G.lieC) ∧
        landauFieldNorm U (fun _ ↦ 1) (φ B) ≤ c) →
      (∀ B ∈ rowPolydisc G ι ρ, (∀ μ x, φ B μ x ∈ G.lie) ∧
        CriticalField S hG (AverageHolo.moveC U (aC S • φ B))) →
      ∀ B ∈ rowPolydiscC G ι ρ, ComplexCriticalField S hG (AverageHolo.moveC U (aC S • φ B)) := by
  obtain ⟨c₁, θ, C, hc₁, -, -, hchart⟩ := retained_supported_background_current_chart hG hGc L hL
  obtain ⟨c₂, -, -, hc₂, -, -, -, hinv⟩ :=
    retained_complex_current_analytic_inverse_of_row_plaquettes hG hGc L hL
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro S hSL hRM ΩD W U hΩ hU hsup hrows hstep ε hε hεc hP ι _ φ ρ hφ hC hR B hB
  obtain ⟨han, hreal, -⟩ := hchart S hSL hRM ΩD W U hΩ hU hsup hrows hstep hε
    (hεc.trans (min_le_left _ _)) hP
  have hPR : ComplexCurrentRowPlaquettes S U ε := by
    apply complexCurrent_row_plaquettes_of_region S U hRM
    · intro c hc x hx
      exact (hstep x (rowBox_mem_dirichlet S hRM (retained_nested_wide_margin ΩD hΩ) c hc hx)).1
    · intro j hj i k x hx
      exact hP j hj i k x ⟨⟨hx.1.2, hx.1.1⟩, ⟨hx.2.1.2, hx.2.1.1⟩, ⟨hx.2.2.1.2, hx.2.2.1.1⟩,
        ⟨hx.2.2.2.2, hx.2.2.2.1⟩⟩
  -- the forms of the family as elements of the space of the forms with values in `𝔤^c`
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] lieCForms S hG,
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lieC) → (Λ A).val = A :=
    ⟨(piF1 hG Set.univ).codRestrict (lieCForms S hG) fun A μ x ↦ QLieC.piF1_mem hG _ A μ x,
      fun A hA ↦ piF1_lie S hG hA⟩
  have hgood : ∀ B ∈ rowPolydiscC G ι ρ, landauFieldNorm U (fun _ ↦ 1) (Λ (φ B)).val ≤ min c₁ c₂ :=
    fun B hB ↦ by rw [hΛ (φ B) (hC B hB).1]; exact (hC B hB).2
  let P := piF1 hG (S.ef ⁻¹' ΩD)
  let Jhat (A : lieCForms S hG) : Form1 N (SequenceAverages.N0 S) :=
    P (retainedComplexCurrent S hG U (retainedComplexTestInverse S U A.val) A.val)
  have h₁ : AnalyticOnNhd ℂ (fun B ↦ Jhat (Λ (φ B))) (rowPolydiscC G ι ρ) := fun B hB ↦
    (han (Λ (φ B)) ((hgood B hB).trans (min_le_left _ _))).comp_of_eq
      (((LinearMap.toContinuousLinearMap Λ).analyticAt _).comp_of_eq (hφ B hB) rfl) rfl
  have h₂ : AnalyticOnNhd ℂ (fun B ↦ P (current (aC S) hG (AverageHolo.moveC U (aC S • φ B))))
      (rowPolydiscC G ι ρ) := fun B hB ↦
    ((LinearMap.toContinuousLinearMap P).analyticAt _).comp_of_eq
      (complexCurrent_analyticAt_of_links S hG (fun B ↦ AverageHolo.moveC U (aC S • φ B)) B
        fun i x ↦ by
          have hφ' : AnalyticAt ℂ (fun B ↦ φ B i x) B :=
            analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hφ B hB) i) x
          change AnalyticAt ℂ (fun B ↦ ((expU (Complex.I • aC S • φ B i x) * U i x : Matˣ) : Mat)) B
          simp only [Units.val_mul, expU_val]
          exact ((NormedSpace.exp_analytic _).comp_of_eq
            ((hφ'.fun_const_smul (c := aC S)).fun_const_smul (c := Complex.I)) rfl).fun_mul
              analyticAt_const) rfl
  have heq := eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG h₁ h₂ (fun B hB ↦ by
    have hBC := rowPolydisc_subset_rowPolydiscC hB
    have hv := hΛ (φ B) (hC B hBC).1
    have h := hreal (Λ (φ B)) ((hgood B hBC).trans (min_le_left _ _))
      (by rw [hv]; exact (hR B hB).1)
    dsimp only at h
    rw [hv] at h
    have := h (hR B hB).2
    change P (retainedComplexCurrent S hG U (retainedComplexTestInverse S U (Λ (φ B)).val)
      (Λ (φ B)).val) = _
    rw [hv]
    exact this) hB
  -- a form with averages `0` lies in the inner domain, and the current `Ĵ` vanishes against it
  intro A hA hQ
  have hPA : P A = A := piF1_eq_self_of_forall_notMem (hG := hG) hA fun i x hx ↦ by
    rw [← support_Qseq_exterior S (AverageHolo.moveC U (aC S • φ B)) A i x
      (continuation_exterior_off_active ΩD hΩ i x hx), hQ]
    rfl
  have hv := hΛ (φ B) (hC B hB).1
  have heq' : P (retainedComplexCurrent S hG U (retainedComplexTestInverse S U (φ B)) (φ B)) =
      P (current (aC S) hG (AverageHolo.moveC U (aC S • φ B))) := by
    have h : P (retainedComplexCurrent S hG U (retainedComplexTestInverse S U (Λ (φ B)).val)
      (Λ (φ B)).val) = P (current (aC S) hG (AverageHolo.moveC U (aC S • φ B))) := heq
    rwa [hv] at h
  have hpair := retainedComplexCurrent_pair S hG U (retainedComplexTestInverse S U (φ B)) (φ B) A hA
  dsimp only at hpair
  rw [hQ, map_zero, map_zero, map_zero] at hpair
  have hsymm (J : Form1 N (SequenceAverages.N0 S)) :
      pairForm1 (aC S) (P J) A = pairForm1 (aC S) J A := by
    have h := CriticalSequence.piF1_symm hG (S.ef ⁻¹' ΩD) (aC S) J A
    exact h.trans (by rw [show piF1 hG (S.ef ⁻¹' ΩD) A = A from hPA])
  rw [pairForm1_symm, ← hsymm, ← heq', hsymm, hpair]

end CoreLean.WilsonLoop
