module

public import CoreLean.WilsonLoop.Core.AnchorFieldTwist
public import CoreLean.WilsonLoop.Core.GluedFamilyPair
public import CoreLean.WilsonLoop.Core.ThirdGluedSegment
public import CoreLean.WilsonLoop.Core.TwoMovesCurl
public import CoreLean.WilsonLoop.Core.ZoneOperationGeometry

/-!
# A holomorphic family of pairs in the gauge which interpolates the values at the anchors

Let a family of pairs over a gauge field `U` satisfy the explicit conditions and the Hölder bound on the imaginary segment, and let `X(z)` be values at the anchors of a label which are holomorphic in `z`, real for real `z`, and of the size `u_i` in the layer `i`. The family in the gauge `e^{il(X)}`
is holomorphic and real too, and it satisfies the same conditions with numbers which grow by multiples of `u_i`.

## Main statements

* `Label.IsAnchorField.twistedFamily`.

## References

* Core, `lem:twist-interpolation`, `lem:membership-twist`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators Transports LatticePaths LatticeKappa Blocks WalkLocal PairConcrete RetainedSmallField PairTerms

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

private theorem gradU_cast {m m' : ℕ} (e : m = m') (a : ℂ) (U : Config N m) (A : Form1 N m) (i : Fin 4 × Fin 4) (x : Site m) : gradU a (U.cast e) (Form1.cast e A) i (x.cast e) = gradU a U A i x := by
  subst e
  rfl

private theorem twistedSecond_offDiag {m : ℕ} (a : ℝ) (U : Config N m) (l : Form0 N m) (J : Form1 N m) (F : SecondEntryForms N m) : (twistedSecond a U l J F).p = (twistedSecond a U l J F.offDiag).p := by
  have hK : (twistedSecond a U l J F).offDiag.K = (twistedSecond a U l J F.offDiag).K := by
    funext μ ν x
    by_cases h : μ = ν
    · subst ν
      simp [twistedSecond, Ad]
    · simp only [SecondEntryForms.offDiag_K_of_ne _ h, twistedSecond]
  have e := (twistedSecond a U l J F).Ds2_offDiag (a : ℂ) U
  rw [hK] at e
  funext μ x
  exact congrArg (fun f : Form1 N m ↦ Ad (zoneTransition l x) (J μ x) - f μ x - D0 (a : ℂ) U (twistedSecond a U l J F).ψ μ x) e.symm

/-- **The family in the gauge which interpolates values at the anchors** (Core, `lem:membership-twist`, along a holomorphic family). -/
theorem Label.IsAnchorField.twistedFamily [NeZero N] {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM he R) (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) (hL : 28 ≤ C.L) (heM : 1 ≤ C.eM) (hn : n ≤ C.k) (hN : 8 < SequenceAverages.N0 D.toSeqDom)
    {U : Config N (SequenceAverages.N0 D.toSeqDom)} {β C₀ r₀ : ℝ} {l : (Site C.size → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form0 N C.size} (H : ℓ.IsAnchorField G (U.cast D.size_eq_N0.symm) β C₀ r₀ l) (hβ : β ≤ 1) (hC₀ : 0 < C₀)
    {Ω : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {Y : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {O : Finset (Site C.size)} (hΩ : Ω = fun i ↦ C.toTorus (ℓ.Ω i)) (hY : Y = C.toTorus O)
    -- the numbers
    {βd CJ : ℝ} {d d' ρ₀ ρ₁ u : ℕ → ℝ} (hβd : βd ∈ Set.Icc (0 : ℝ) 1) (hCJ : 0 < CJ) (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) (h₀ : ∀ i, 0 ≤ ρ₀ i) (h₁ : ∀ i, ρ₁ i ∈ Set.Icc (0 : ℝ) (1 / 64)) (hsm : ∀ i, (C.L : ℝ) ^ 2 * ρ₁ i ≤ 1 / 512)
    (hu : ∀ i, 0 ≤ u i) (hu₀ : ∀ i ≤ n, u i ≤ r₀) (hu₁ : ∀ i, max 1 C₀ * u i ≤ 1 / 2048) (hp : ∀ i ≤ n, (1 + 2 ^ 9 * (max 1 C₀ * u i)) * (d i * ρ₀ i) ≤ d' i * ρ₀ i) (ha : ∀ i ≤ n, d i * ρ₁ i + 22100 * (max 1 C₀ * u i) ≤ d' i * ρ₁ i)
    -- the values at the anchors
    {X : ℂ → Site C.size → Matrix (Fin N) (Fin N) ℂ} (hXa : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x, AnalyticAt ℂ (fun z ↦ X z x) (y * Complex.I)) (hXr : ∀ᶠ x : ℝ in 𝓝 0, ∀ a, X x a ∈ G.lie)
    (hX : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ a, X (y * Complex.I) a ∈ G.lieC) ∧ ∀ a ∈ ℓ.anchors, ‖X (y * Complex.I) a‖ ≤ u (ℓ.toDomainSeq.toDomSeq.sc a))
    -- the family
    {W : ℂ → Config N (SequenceAverages.N0 D.toSeqDom)} {F : ℂ → BaseForms N D.toSeqDom}
    (hWa : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ FormsAnalyticAt (S := D.toSeqDom) Y F (y * Complex.I))
    (hWr : ∀ᶠ x : ℝ in 𝓝 0, (∀ μ b, W x μ b ∈ G.carrier) ∧ FormsReal (S := D.toSeqDom) G Y (F x))
    (hW : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions D.toSeqDom G βd Ω n Y d ρ₀ ρ₁ CJ (W (y * Complex.I)) (current (aC D.toSeqDom) hG (W (y * Complex.I))) U (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p ∧
      HasHolderBound D.toSeqDom β Ω n Y (fun i ↦ d i * ρ₁ i) U (F (y * Complex.I)).A) :
    ∃ (W' : ℂ → Config N (SequenceAverages.N0 D.toSeqDom)) (F' : ℂ → BaseForms N D.toSeqDom), (∀ z, W' z = (((W z).cast D.size_eq_N0.symm).gauge fun x ↦ expU (Complex.I • l (X z) x)).cast D.size_eq_N0) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ (W' z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ FormsAnalyticAt (S := D.toSeqDom) Y F' (y * Complex.I)) ∧
      (∀ᶠ x : ℝ in 𝓝 0, (∀ μ b, W' x μ b ∈ G.carrier) ∧ FormsReal (S := D.toSeqDom) G Y (F' x)) ∧
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions D.toSeqDom G βd Ω n Y d' ρ₀ ρ₁ CJ (W' (y * Complex.I)) (current (aC D.toSeqDom) hG (W' (y * Complex.I))) U (F' (y * Complex.I)).A (F' (y * Complex.I)).K (F' (y * Complex.I)).ψ (F' (y * Complex.I)).p ∧
        HasHolderBound D.toSeqDom β Ω n Y (fun i ↦ d' i * ρ₁ i) U (F' (y * Complex.I)).A := by
  have e : C.size = SequenceAverages.N0 D.toSeqDom := D.size_eq_N0
  have hfin : fineSet D.toSeqDom (C.toTorus O) = Site.cast D.size_eq_N0 '' (O : Set (Site C.size)) := D.ef_preimage_toTorus O
  have hsite : Function.Surjective (Site.cast D.size_eq_N0) := Site.cast_surjective D.size_eq_N0
  have ha₀ : 0 < C.spacing 0 := C.spacing_pos 0
  subst hY
  -- the family on the lattice of the labels
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : Config N C.size, U₀ = U.cast D.size_eq_N0.symm := ⟨_, rfl⟩
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℂ → Config N C.size, ∀ z, W₀ z = (W z).cast D.size_eq_N0.symm := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℂ → Form1 N C.size, ∀ z, A₀ z = Form1.cast D.size_eq_N0.symm (F z).A := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℂ → SecondEntryForms N C.size, ∀ z, E₀ z = (⟨(F z).K, (F z).ψ, (F z).p⟩ : SecondEntryForms N (SequenceAverages.N0 D.toSeqDom)).cast D.size_eq_N0.symm := ⟨_, fun _ ↦ rfl⟩
  have hU₁ : U₀.cast D.size_eq_N0 = U := by rw [hU₀, Config.cast_cast, Config.cast_rfl]
  have hW₁ (z : ℂ) : (W₀ z).cast D.size_eq_N0 = W z := by rw [hW₀, Config.cast_cast, Config.cast_rfl]
  have hA₁ (z : ℂ) : Form1.cast D.size_eq_N0 (A₀ z) = (F z).A := by rw [hA₀, Form1.cast_cast, Form1.cast_rfl]
  have hE₁ (z : ℂ) : (E₀ z).cast D.size_eq_N0 = ⟨(F z).K, (F z).ψ, (F z).p⟩ := by rw [hE₀]; exact SecondEntryForms.cast_cast_symm D.size_eq_N0 _
  have hcur (V : Config N C.size) : Form1.cast D.size_eq_N0 (current (C.spacing 0 : ℂ) hG V) = current (aC D.toSeqDom) hG (V.cast D.size_eq_N0) := by
    funext μ x
    obtain ⟨x, rfl⟩ := hsite x
    rw [Form1.cast_apply_cast, D.aC_toSeqDom, current_cast]
  rw [← hU₀] at H
  have eW (z : ℂ) (μ : Fin 4) (x : Site C.size) : W₀ z μ x = W z μ (x.cast D.size_eq_N0) := by rw [← hW₁, Config.cast_apply_cast]
  have eA (z : ℂ) (μ : Fin 4) (x : Site C.size) : A₀ z μ x = (F z).A μ (x.cast D.size_eq_N0) := by rw [← hA₁, Form1.cast_apply_cast]
  have eK (z : ℂ) (μ ν : Fin 4) (x : Site C.size) : (E₀ z).K μ ν x = (F z).K μ ν (x.cast D.size_eq_N0) := by rw [← SecondEntryForms.cast_K_apply_cast D.size_eq_N0, hE₁]
  have eψ (z : ℂ) (x : Site C.size) : (E₀ z).ψ x = (F z).ψ (x.cast D.size_eq_N0) := by rw [← SecondEntryForms.cast_ψ_apply_cast D.size_eq_N0, hE₁]
  -- the conditions at a point of the segment
  have hq (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ZoneRep D G βd ℓ.Ω n O d ρ₀ ρ₁ CJ (W₀ (y * Complex.I)) (current (C.spacing 0 : ℂ) hG (W₀ (y * Complex.I))) U₀ (A₀ (y * Complex.I)) (E₀ (y * Complex.I)) := by
    have h := (hW y hy).1
    unfold ZoneRep
    rw [hcur, hW₁, hU₁, hA₁, hE₁, ← hΩ]
    exact h
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hUr : IsGField G U₀ := fun μ x ↦ by
    have h := (hW 0 h0).1.real_mem μ (x.cast D.size_eq_N0)
    rwa [← hU₁, Config.cast_apply_cast] at h
  have hsize (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : TwistSize (S := D.toSeqDom) (C.toTorus O) (fun i ↦ C.toTorus (ℓ.Ω i)) n (U₀.cast D.size_eq_N0) (Form0.castₗ D.size_eq_N0 (l (X (y * Complex.I)))) (fun i ↦ max 1 C₀ * u i) :=
    Label.IsAnchorField.twistSize D H hu (hX y hy).2 O
  have hΛ (i : ℕ) : 0 ≤ max 1 C₀ * u i := mul_nonneg (zero_le_one.trans (le_max_left 1 C₀)) (hu i)
  have hdρ (i : ℕ) : 0 ≤ d i * ρ₁ i ∧ d i * ρ₁ i ≤ ρ₁ i := ⟨mul_nonneg (hd i).1 (h₁ i).1, mul_le_of_le_one_left (h₁ i).1 (hd i).2⟩
  have hbond (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn O) :
      ‖l (X (y * Complex.I)) b.2‖ + ‖Ad (W₀ (y * Complex.I) b.1 b.2) (l (X (y * Complex.I)) (b.2 + unit C.size b.1))‖ < 1 / 10 ∧
        C.spacing 0 * ‖twistField (C.spacing 0) (W₀ (y * Complex.I)) (l (X (y * Complex.I))) b.1 b.2‖ + C.spacing 0 * ‖A₀ (y * Complex.I) b.1 b.2‖ < 1 / 10 :=
    ZoneRep.zoneSmall D ℓ.Ω_zero (hq y hy) (fun i ↦ ((hdρ i).2.trans (h₁ i).2).trans (by norm_num)) hu₁ (hsize y hy) hb
  have hla (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (x : Site C.size) : AnalyticAt ℂ (fun z ↦ l (X z) x) (y * Complex.I) := by
    have h₂ : AnalyticAt ℂ (fun z ↦ X z) (y * Complex.I) := analyticAt_pi_iff.2 (hXa y hy)
    exact ((LinearMap.toContinuousLinearMap ((LinearMap.proj (R := ℂ) (φ := fun _ : Site C.size ↦ Matrix (Fin N) (Fin N) ℂ) x).comp l)).analyticAt (X (y * Complex.I))).comp_of_eq (f := fun z ↦ X z) h₂ rfl
  have hta (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (x : Site C.size) : AnalyticAt ℂ (fun z ↦ (zoneTransition (l (X z)) x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := analyticAt_expU (hla y hy x) Complex.I
  have hWa' (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun z ↦ (W₀ z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    simp only [eW]
    exact (hWa y hy).1 μ _
  have hAa (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn O) : AnalyticAt ℂ (fun z ↦ A₀ z b.1 b.2) (y * Complex.I) := by
    simp only [eA]
    exact (hWa y hy).2.A b.1 _ ((cast_mem_bondsOf_fineSet_iff hfin).2 hb)
  -- the new family
  obtain ⟨T, hT⟩ : ∃ T : ℂ → SecondEntryForms N C.size, ∀ z, T z = twistedSecond (C.spacing 0) U₀ (l (X z)) (current (C.spacing 0 : ℂ) hG (W₀ z)) (E₀ z) := ⟨_, fun _ ↦ rfl⟩
  refine ⟨fun z ↦ ((W₀ z).gauge (zoneTransition (l (X z)))).cast D.size_eq_N0, fun z ↦ ⟨Form1.cast D.size_eq_N0 (twistedFirst (C.spacing 0) (W₀ z) (l (X z)) (A₀ z)), ((T z).cast D.size_eq_N0).K, ((T z).cast D.size_eq_N0).ψ, ((T z).cast D.size_eq_N0).p, (F z).base⟩,
    fun z ↦ congrArg (fun V : Config N C.size ↦ (V.gauge (zoneTransition (l (X z)))).cast D.size_eq_N0) (hW₀ z), fun y hy ↦ ⟨fun μ x ↦ ?_, ⟨fun μ x hx ↦ ?_, fun μ ν x hμν hx ↦ ?_, fun x hx ↦ ?_, fun μ x hx ↦ ?_, (hWa y hy).2.base⟩⟩, ?_, fun y hy ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hsite x
    simp only [Config.cast_apply_cast]
    exact Config.analyticAt_gauge_apply_of_analyticAt (U := W₀) (u := fun z ↦ zoneTransition (l (X z))) (hWa' y hy) (hta y hy) μ x
  · obtain ⟨x, rfl⟩ := hsite x
    have hb : (μ, x) ∈ bondsIn O := (cast_mem_bondsOf_fineSet_iff hfin).1 hx
    simp only [Form1.cast_apply_cast]
    exact analyticAt_twistedFirst (b := (μ, x)) (W := W₀) (A := A₀) (u := fun z ↦ l (X z)) ha₀ (hWa' y hy μ x) (hAa y hy hb) (hla y hy) (hbond y hy hb)
  · obtain ⟨x, rfl⟩ := hsite x
    simp only [SecondEntryForms.cast_K_apply_cast, hT, twistedSecond, eK]
    exact SFBounds.Ad_analyticAt (W := fun z ↦ zoneTransition (l (X z)) x) (hta y hy x) ((hWa y hy).2.K μ ν _ hμν hx)
  · obtain ⟨x, rfl⟩ := hsite x
    simp only [SecondEntryForms.cast_ψ_apply_cast, hT, twistedSecond, AdF0, eψ]
    exact SFBounds.Ad_analyticAt (W := fun z ↦ zoneTransition (l (X z)) x) (hta y hy x) ((hWa y hy).2.ψ _ hx)
  · obtain ⟨x, rfl⟩ := hsite x
    have hb : (μ, x) ∈ innerBondsIn O := (isInteriorBond_fineSet_cast_iff hfin).1 hx
    simp only [SecondEntryForms.cast_p_apply_cast, hT]
    simp only [twistedSecond_offDiag (C.spacing 0) U₀ _ _ (E₀ _)]
    refine analyticAt_twistedSecond_p (b := (μ, x)) (X := O) (u := fun z ↦ l (X z)) (J := fun z ↦ current (C.spacing 0 : ℂ) hG (W₀ z)) (F := fun z ↦ (E₀ z).offDiag) (C.spacing 0) U₀ hb (hla y hy)
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current (U := W₀) (C.spacing 0 : ℂ) hG (hWa' y hy)) μ) x) (fun w κ ι hw ↦ ?_) fun w hw ↦ ?_
    · by_cases h : κ = ι
      · subst h
        simp only [SecondEntryForms.offDiag_K_self]
        exact analyticAt_const
      · simp only [SecondEntryForms.offDiag_K_of_ne _ h, eK]
        exact (hWa y hy).2.K κ ι _ h ((plaqIn_fineSet_cast_iff hfin).2 hw)
    · simp only [SecondEntryForms.offDiag_ψ, eψ]
      exact (hWa y hy).2.ψ _ (D.ef_cast_mem_toTorus_iff.2 hw)
  · -- the family is real for real members
    have hx₀ : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 0) := Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
    have hz : ((0 : ℝ) : ℂ) * Complex.I = 0 := by rw [Complex.ofReal_zero, zero_mul]
    have hs : ∀ᶠ z : ℂ in 𝓝 0, ∀ b ∈ bondsIn O, ‖l (X z) b.2‖ + ‖Ad (W₀ z b.1 b.2) (l (X z) (b.2 + unit C.size b.1))‖ < 1 / 10 ∧ C.spacing 0 * ‖twistField (C.spacing 0) (W₀ z) (l (X z)) b.1 b.2‖ + C.spacing 0 * ‖A₀ z b.1 b.2‖ < 1 / 10 := by
      refine (eventually_all_finset _).2 fun b hb ↦ ?_
      have ht := hbond 0 h0 hb
      have hl₀ := hla 0 h0
      have hw₀ := hWa' 0 h0 b.1 b.2
      have hA₂ := hAa 0 h0 hb
      rw [hz] at ht hw₀ hA₂
      simp only [hz] at hl₀
      have had : AnalyticAt ℂ (fun z ↦ Ad (W₀ z b.1 b.2) (l (X z) (b.2 + unit C.size b.1))) 0 := SFBounds.Ad_analyticAt (W := fun z ↦ W₀ z b.1 b.2) hw₀ (hl₀ (b.2 + unit C.size b.1))
      have htw : AnalyticAt ℂ (fun z ↦ twistField (C.spacing 0) (W₀ z) (l (X z)) b.1 b.2) 0 :=
        analyticAt_twistField_of_analyticAt (a := C.spacing 0) (V := W₀) (lam := fun z ↦ l (X z)) (μ := b.1) (hl₀ b.2) (hl₀ _) hw₀ (ht.1.trans (by linarith only [Real.log_two_gt_d9]))
      exact (((hl₀ b.2).continuousAt.norm.add had.continuousAt.norm).eventually_lt_const ht.1).and (((htw.continuousAt.norm.const_mul _).add (hA₂.continuousAt.norm.const_mul _)).eventually_lt_const ht.2)
    filter_upwards [hWr, hXr, hx₀.eventually hs] with t hWt hXt hst
    have hl : ∀ x, l (X t) x ∈ G.lie := H.mem_lie (X t) hXt
    have hW₂ (μ : Fin 4) (x : Site C.size) : W₀ t μ x ∈ G.carrier := by rw [eW]; exact hWt.1 μ _
    have hg (x : Site C.size) : zoneTransition (l (X t)) x ∈ G.carrier := GaugeGroup.expU_I_smul_mem (hl x)
    refine ⟨fun μ x ↦ ?_, ⟨fun μ x hx ↦ ?_, fun μ ν x hμν hx ↦ ?_, fun x hx ↦ ?_, fun μ x hx ↦ ?_, hWt.2.base⟩⟩
    · obtain ⟨x, rfl⟩ := hsite x
      rw [Config.cast_apply_cast]
      exact Config.gauge_mem hW₂ hg μ x
    · obtain ⟨x, rfl⟩ := hsite x
      have hb : (μ, x) ∈ bondsIn O := (cast_mem_bondsOf_fineSet_iff hfin).1 hx
      simp only [Form1.cast_apply_cast]
      exact twistedFirst_mem_lie (b := (μ, x)) hG ha₀ (hW₂ μ x) (by rw [eA]; exact hWt.2.A μ _ hx) hl (hst (μ, x) hb)
    · obtain ⟨x, rfl⟩ := hsite x
      simp only [SecondEntryForms.cast_K_apply_cast, hT, twistedSecond, eK]
      exact G.Ad_mem_lie (hg x) (hWt.2.K μ ν _ hμν hx)
    · obtain ⟨x, rfl⟩ := hsite x
      simp only [SecondEntryForms.cast_ψ_apply_cast, hT, twistedSecond, AdF0, eψ]
      exact G.Ad_mem_lie (hg x) (hWt.2.ψ _ hx)
    · obtain ⟨x, rfl⟩ := hsite x
      have hb : (μ, x) ∈ innerBondsIn O := (isInteriorBond_fineSet_cast_iff hfin).1 hx
      simp only [SecondEntryForms.cast_p_apply_cast, hT]
      rw [twistedSecond_offDiag]
      refine twistedSecond_p_mem_lie (b := (μ, x)) (X := O) hG (C.spacing 0) hUr hb hl (current_mem_lie hG (C.spacing 0) hW₂ μ x) (fun w κ ι hw ↦ ?_) fun w hw ↦ ?_
      · by_cases h : κ = ι
        · subst h
          rw [SecondEntryForms.offDiag_K_self]
          exact G.zero_mem_lie
        · rw [SecondEntryForms.offDiag_K_of_ne _ h, eK]
          exact hWt.2.K κ ι _ h ((plaqIn_fineSet_cast_iff hfin).2 hw)
      · rw [SecondEntryForms.offDiag_ψ, eψ]
        exact hWt.2.ψ _ (D.ef_cast_mem_toTorus_iff.2 hw)
  · -- the explicit conditions
    have hlC : ∀ x, l (X (y * Complex.I)) x ∈ G.lieC := H.mem_lieC (X (y * Complex.I)) (hX y hy).1
    have h := ZoneRep.zoneTwist D hG hGc (k := 0) (d' := d') (m := fun i ↦ max 1 C₀ * u i) (ZoneSetup.zoneCubes D O) hN hβd.1 hβd.2 ℓ.Ω_zero (fun i _ ↦ ℓ.Ω_succ_subset i) hn hd h₀ h₁ hCJ (hq y hy) hlC (fun i ↦ ⟨hΛ i, hu₁ i⟩) (hsize y hy) hp
      fun i hi ↦ (by linarith only [hΛ i] : d i * ρ₁ i + 2 ^ 9 * (max 1 C₀ * u i) ≤ d i * ρ₁ i + 22100 * (max 1 C₀ * u i)).trans (ha i hi)
    rw [← current_gauge (C.spacing 0 : ℂ) hG (W₀ (y * Complex.I)) (u := zoneTransition (l (X (y * Complex.I)))) fun x ↦ GaugeGroup.expU_I_smul_mem_complexified (hlC x)] at h
    unfold ZoneRep at h
    rw [hcur, hU₁, ← hΩ, ← hT] at h
    exact h
  · -- the Hölder bound
    have hrep : EqOnBondsIn O (W₀ (y * Complex.I)) (expMul (C.spacing 0 : ℂ) (A₀ (y * Complex.I)) U₀) := fun b hb ↦ by
      have h := (hW y hy).1.rep b.1 _ ((cast_mem_bondsOf_fineSet_iff hfin).2 hb)
      rw [← eW, ← eA, D.aC_toSeqDom, ← hU₁, Config.cast_apply_cast] at h
      exact h
    have hunit : ∀ x ∈ O, ∀ w, d1 x w ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc x → (∀ κ ι, plaqCorners w κ ι ⊆ O) → unitNorm U₀ (A₀ (y * Complex.I)) (C.spacing (ℓ.toDomainSeq.toDomSeq.sc x)) w ≤ 1 / 256 := by
      intro x _ w hxw hw
      obtain ⟨j, hj, -⟩ := exists_inLayer (S := D.toSeqDom) (Ω := Ω) (by rw [hΩ]; exact (congrArg C.toTorus ℓ.Ω_zero).trans C.toTorus_univ) n (Site.cast D.size_eq_N0 w)
      have hjw : ℓ.toDomainSeq.toDomSeq.sc w = j := Label.sc_eq_of_inLayer D (by rw [hΩ] at hj; exact hj)
      have hxj : ℓ.toDomainSeq.toDomSeq.sc x ≤ j + 1 := hjw ▸ ℓ.sc_le_succ_of_dinf_le hL heM ((dinf_le_d1 x w).trans (hxw.trans (Nat.le_add_right _ 5)))
      have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast (by omega : 1 ≤ C.L)
      have hsp : C.spacing (ℓ.toDomainSeq.toDomSeq.sc x) ≤ C.L * C.spacing j := by
        rw [C.spacing_eq_pow_mul (ℓ.toDomainSeq.toDomSeq.sc x), C.spacing_eq_pow_mul j, ← mul_assoc, ← pow_succ']
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL₁ hxj) ha₀.le
      have k₁ : unitNorm U₀ (A₀ (y * Complex.I)) (C.spacing j) w ≤ d j * ρ₁ j + d j * ρ₁ j := by
        refine unitNorm_le_add (S := C.toScales) (C.spacing_pos j).le (hdρ j).1 (hdρ j).1 (fun κ ↦ ?_) fun i ↦ ?_
        · obtain ⟨c₁, c₂, -, -⟩ := plaqCorners_subset_iff.1 (hw κ κ)
          have h := (hW y hy).1.form_sup j _ hj κ ((cast_mem_bondsOf_fineSet_iff hfin).2 (mem_bondsIn.2 ⟨c₁, c₂⟩))
          rwa [D.sp_toSeqDom, ← eA] at h
        · have h := (hW y hy).1.form_grad j _ hj i.1 i.2 ((plaqIn_fineSet_cast_iff hfin).2 (hw i.1 i.2))
          rwa [D.sp_toSeqDom, D.aC_toSeqDom, ← hU₁, ← hA₁, gradU_cast] at h
      have k₂ : unitNorm U₀ (A₀ (y * Complex.I)) (C.spacing (ℓ.toDomainSeq.toDomSeq.sc x)) w ≤ (C.L : ℝ) ^ 2 * unitNorm U₀ (A₀ (y * Complex.I)) (C.spacing j) w := unitNorm_le_sq_mul (S := C.toScales) (C.spacing_pos _).le (C.spacing_pos j).le hL₁ hsp
      have k₃ : (C.L : ℝ) ^ 2 * unitNorm U₀ (A₀ (y * Complex.I)) (C.spacing j) w ≤ (C.L : ℝ) ^ 2 * (ρ₁ j + ρ₁ j) := mul_le_mul_of_nonneg_left (k₁.trans (add_le_add (hdρ j).2 (hdρ j).2)) (sq_nonneg _)
      have k₄ := hsm j
      rw [mul_add] at k₃
      linarith only [k₂, k₃, k₄]
    have hh := (hW y hy).2
    rw [← hU₁, ← hA₁] at hh
    have h := Label.IsAnchorField.hasHolderBound_twistedFirst (ℓ := ℓ) (h := fun i ↦ d i * ρ₁ i) (O := O) D H hUr hβ hC₀ hu hu₀ (fun i _ ↦ (hu₁ i).trans (by norm_num)) (hX y hy).2 hΩ rfl hrep (fun i ↦ ⟨(hdρ i).1, (hdρ i).2.trans (h₁ i).2⟩) hunit hh
    rw [hU₁] at h
    exact fun i x hx μ ν x' γ h₂ h₃ h₄ h₅ ↦ (h i x hx μ ν x' γ h₂ h₃ h₄ h₅).trans (ha i hx.le)

end CoreLean.WilsonLoop

end
