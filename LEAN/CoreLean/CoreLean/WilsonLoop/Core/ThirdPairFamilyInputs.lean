module

public import CoreLean.WilsonLoop.Core.InnerFamilyExcess
public import CoreLean.WilsonLoop.Core.InnerFamilyExplicit
public import CoreLean.WilsonLoop.Core.ThirdCentreRegular
public import CoreLean.WilsonLoop.Core.ThirdCentreTransition
public import CoreLean.WilsonLoop.Core.ThirdGluedGauge
public import CoreLean.WilsonLoop.Core.ThirdGluedSetup
public import CoreLean.WilsonLoop.Core.ZoneTransition

/-!
# The two representations of the third configuration

Core `prop:third-pair` and `prop:membership-chain`. The inner representative
is the move of the real centre. Both of its forms of degree zero and two
vanish. The outer representative uses the fixed gauge at zero.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZoneSetup

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths RetainedGauge Transports GridMaps PairTerms Blocks LatticeKappa

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {N : ℕ} [NeZero N] {G : GaugeGroup N}
  {P : ZoneSetup D G} {n j h w : ℕ} {ρ : StepRadii} {θb K b q s β : ℝ}
  {W X Y T : Finset (Site C.size)} {Ω : ℕ → Finset (Site C.size)} {U : Config N C.size}
  {e R' : ℕ} {he' : e ≤ C.mT} [NeZero R'] {D' : DomainSeq C.toScales e he' R'}

/-- The numbers used after choosing the annulus and its `ThirdZoneNumbers`. -/
structure ThirdPairFamilyNumbers (P : ZoneSetup D G) (D' : DomainSeq C.toScales e he' R')
    (ρ : StepRadii) (h : ℕ) (θb K b q : ℝ) (p d : Site C.size → ℝ) : Prop where
  /-- The regularity radii of `def:evaluation-pairs`. -/
  reg : ∀ i ≤ P.j, 16 * ρ.CJ * ρ.reg i ≤ ρ.ρ₀ i
  /-- The scaled bound of `prop:membership-chain`(c). -/
  inner : ∀ x ∈ P.I, ∀ i ≤ P.j, x ∈ layerOf P.Ω P.j P.I i →
    i ≤ D'.toDomSeq.sc x ∧ C.spacing i / D'.spacingAt x *
      (b * oldLayerDecay C.L h (D'.toDomSeq.sc x)) ≤ (ρ.θ - θb) * innerNu ρ K * ρ.ρ₀ i
  /-- The spacing on the zone of `eq:third-pair-gauge`. -/
  scale : ∀ x ∈ P.E, P.h ≤ D'.toDomSeq.sc x
  /-- The unscaled logarithm in `prop:third-pair`(iii), including the
  change from the second reference to the gauge at zero. -/
  transition : ∀ x ∈ P.E, let a := (1 + p x) * (1 + 2 * d x) - 1
    d x ≤ 1 ∧ a < 1 ∧ (a + a) / (1 - a) ≤ q

/-- The data for `eq:third-pair-entry` at one parameter. -/
def thirdPairValues (P : ZoneSetup D G) (V : Config N C.size) (A H : Form1 N C.size)
    (F : SecondEntryForms N C.size)
    (k u g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Values N C.size :=
  ⟨V.gauge g, expMul (C.spacing 0 : ℂ) H P.U, A, H, F,
    SecondEntryForms.ofP (P.entry P.U) + moveEntryForms C.toScales P.lie H P.U 0 P.U,
    fun x ↦ (k x)⁻¹ * u x * (g x)⁻¹⟩

/-- Read the transferred outer family of `centreOuterFamily` in the coordinates
of the annulus of `prop:third-pair`(iii). On the whole outer set it has the factors `c⁺_{n,i}` up to the
reserve. On a set `T'` around the transition it has moreover the bounds `r₀`, `r₁` in the one unit `a_h`,
which are small: the unit of the argument is `a_n` there. The off-diagonal projection removes
the unused diagonal of the two-form before reading the analytic data. -/
theorem IsThirdZone.thirdPairOuter (H : P.IsThirdZone W X Y w n j h ρ θb K b q s β Ω U)
    {V : ℂ → Config N C.size} {F : ℂ → BaseForms N D.toSeqDom}
    {r₀ r₁ rs : ℕ → ℝ} {T' : Finset (Site C.size)} (hv : ρ.IsValid N C.L) (hjn : j = n)
    (hrs : ∀ i ≤ n, zoneReserve ρ n i ≤ rs i)
    (hT : P.O ⊆ T) (hZ : P.Z ⊆ T') (hE : ∀ x ∈ P.E, ∀ μ ν, plaqCorners x μ ν ⊆ T')
    (hr₀ : r₀ h ≤ q) (hr₁ : r₁ h ≤ q)
    (hl : ∀ x ∈ P.Z, ∀ i ≤ P.j, x ∈ layerOf P.Ω P.j P.Z i →
      i ≤ h ∧ C.spacing i / C.spacing h * q ≤ innerNu ρ K * ρ.ρ₀ i)
    (hV : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ
      (fun z ↦ ((V z).cast D.size_eq_N0 μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hF : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      FormsAnalyticAt (S := D.toSeqDom) (C.toTorus T) F (y * Complex.I))
    (hr : ∀ᶠ x : ℝ in 𝓝 0, IsGField G ((V x).cast D.size_eq_N0) ∧
      FormsReal (S := D.toSeqDom) G (C.toTorus T) (F x))
    (hfar : ∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
      ExplicitConditions D.toSeqDom G P.β (fun i ↦ C.toTorus (P.Ω i)) P.j (C.toTorus T) (fun i ↦ ρ.factor .large n i - rs i)
        ρ.ρ₀ ρ.ρ₁ P.CJ ((V z).cast D.size_eq_N0)
        (current (aC D.toSeqDom) P.lie ((V z).cast D.size_eq_N0)) (P.U.cast D.size_eq_N0)
        (F z).A (F z).K (F z).ψ (F z).p)
    (he : ∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
      ExplicitConditions D.toSeqDom G P.β (fun _ ↦ Set.univ) h (C.toTorus T') (fun _ ↦ 1)
        r₀ r₁ P.CJ ((V z).cast D.size_eq_N0)
        (current (aC D.toSeqDom) P.lie ((V z).cast D.size_eq_N0)) (P.U.cast D.size_eq_N0)
        (F z).A (F z).K (F z).ψ (F z).p) :
    let A := fun z ↦ Form1.cast D.size_eq_N0.symm (F z).A
    let L := fun z ↦ (⟨(F z).K, (F z).ψ, (F z).p⟩ :
      SecondEntryForms N (SequenceAverages.N0 D.toSeqDom)).cast D.size_eq_N0.symm
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
      P.Holds P.O P.dO (V z) (A z) (L z) ∧ P.Holds P.Z P.dOZ (V z) (A z) (L z) ∧
      ∀ x ∈ P.E, unitNorm P.U (A z) (C.spacing P.h) x ≤ 2 * q) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (∀ μ x, AnalyticAt ℂ (fun z ↦ (V z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
      (∀ a ∈ bondsIn P.O, AnalyticAt ℂ (fun z ↦ A z a.1 a.2) (y * Complex.I)) ∧
      SecondEntryForms.IsAnalyticOn P.O (fun z ↦ (L z).offDiag) (y * Complex.I)) ∧
    (∀ᶠ x : ℝ in 𝓝 0, IsGField G (V x) ∧ (∀ a ∈ bondsIn P.O, A x a.1 a.2 ∈ G.lie) ∧
      (L x).offDiag.IsRealOn G P.O) := by
  intro A L
  have hT' := D.ef_preimage_toTorus T
  have hA (z) : Form1.cast D.size_eq_N0 (A z) = (F z).A := by
    simp only [A, Form1.cast_cast, Form1.cast_rfl]
  have hL (z) : (L z).cast D.size_eq_N0 = ⟨(F z).K, (F z).ψ, (F z).p⟩ :=
    SecondEntryForms.cast_cast_symm _ _
  have eA (z μ x) : A z μ x = (F z).A μ (x.cast D.size_eq_N0) := by
    rw [← hA, Form1.cast_apply_cast]
  have eK (z μ ν x) : (L z).K μ ν x = (F z).K μ ν (x.cast D.size_eq_N0) := by
    rw [← SecondEntryForms.cast_K_apply_cast D.size_eq_N0, hL]
  have eψ (z x) : (L z).ψ x = (F z).ψ (x.cast D.size_eq_N0) := by
    rw [← SecondEntryForms.cast_ψ_apply_cast D.size_eq_N0, hL]
  have ep (z μ x) : (L z).p μ x = (F z).p μ (x.cast D.size_eq_N0) := by
    rw [← SecondEntryForms.cast_p_apply_cast D.size_eq_N0, hL]
  have hb {a} (ha : a ∈ bondsIn P.O) :=
    (cast_mem_bondsOf_fineSet_iff hT').2 (bondsIn_mono hT ha)
  have hK {x μ ν} (hp : plaqCorners x μ ν ⊆ P.O) :=
    (plaqIn_fineSet_cast_iff hT').2 (hp.trans hT)
  have hψ {x} (hx : x ∈ P.O) : x.cast D.size_eq_N0 ∈ fineSet D.toSeqDom (C.toTorus T) :=
    D.ef_cast_mem_toTorus_iff.2 (hT hx)
  have hp {a} (ha : a ∈ innerBondsIn P.O) :=
    isInteriorBond_fineSet_cast hT' (innerBondsIn_mono hT ha)
  refine ⟨?_, ?_, ?_⟩
  · intro y hy z
    refine ⟨?_, H.thirdOuterZone (V := V z) (A := A z) (F := L z) hZ hE ?_ hr₀ hr₁ hl⟩
    · have hanti (i) (hi : i < P.j) : C.toTorus (P.Ω (i + 1)) ⊆ C.toTorus (P.Ω i) := C.toScales.toTorus_mono (P.anti i hi)
      have h0 : C.toTorus (P.Ω 0) = Set.univ := by rw [P.zero]; exact C.toScales.toTorus_univ
      have hd (i) (hi : i ≤ P.j) : ρ.factor .large n i - rs i ≤ P.dO i := by
        rw [H.outside, zoneOutside, zoneTarget, ite_eq_right (hjn.not_lt), hjn]
        exact sub_le_sub_left (hrs i ((hi.trans_eq H.scale).trans_eq hjn)) _
      have h₁ := ExplicitConditions.mono_products (S := D.toSeqDom) (Ω := fun i ↦ C.toTorus (P.Ω i)) (j := P.j) (X' := C.toTorus T) (X := C.toTorus P.O)
        (d' := fun i ↦ ρ.factor .large n i - rs i) (d := P.dO) (ρ₀' := ρ.ρ₀) (ρ₀ := ρ.ρ₀) (ρ₁' := ρ.ρ₁) (ρ₁ := ρ.ρ₁) P.exponent.1 h0 hanti (C.toScales.toTorus_mono hT)
        (fun i hi ↦ mul_le_mul_of_nonneg_right (hd i hi) (hv.ρ₀_nonneg i)) (fun i hi ↦ mul_le_mul_of_nonneg_right (hd i hi) (hv.ρ₁_nonneg i)) P.pos.le (hfar y hy)
      unfold Holds ZoneRep
      rw [entry, Form1.cast_current, ← D.aC_toSeqDom, hA, hL, H.plaquette, H.form]
      exact h₁
    · rw [entry, Form1.cast_current, ← D.aC_toSeqDom, hA, hL]
      exact he y hy
  · intro y hy
    have h := hF y hy
    refine ⟨fun μ x ↦ ?_, fun a ha ↦ ?_, fun x μ ν hx ↦ ?_, fun x hx ↦ ?_, fun a ha ↦ ?_⟩
    · simpa only [Config.cast_apply_cast] using hV y hy μ (x.cast D.size_eq_N0)
    · simp only [eA]
      exact h.A _ _ (hb ha)
    · by_cases hn : μ = ν
      · subst ν
        simp only [SecondEntryForms.offDiag_K_self]
        exact analyticAt_const
      · simp only [fun z ↦ (L z).offDiag_K_of_ne hn, eK]
        exact h.K _ _ _ hn (hK hx)
    · simp only [SecondEntryForms.offDiag, eψ]
      exact h.ψ _ (hψ hx)
    · simp only [SecondEntryForms.offDiag, ep]
      exact h.p _ _ (hp ha)
  · filter_upwards [hr] with x hx
    have h := hx.2
    refine ⟨(isGField_cast _).1 hx.1, fun a ha ↦ ?_, fun y μ ν hy ↦ ?_,
      fun y hy ↦ ?_, fun a ha ↦ ?_⟩
    · rw [eA]
      exact h.A _ _ (hb ha)
    · by_cases hn : μ = ν
      · subst ν
        rw [SecondEntryForms.offDiag_K_self]
        exact G.zero_mem_lie
      · rw [SecondEntryForms.offDiag_K_of_ne _ hn, eK]
        exact h.K _ _ _ hn (hK hy)
    · change (L x).ψ y ∈ G.lie
      rw [eψ]
      exact h.ψ _ (hψ hy)
    · change (L x).p a.1 a.2 ∈ G.lie
      rw [ep]
      exact h.p _ _ (hp ha)

/-- Construct the inputs of `thirdPairSegment` from the conclusions of
`exists_family_thirdInner`, `thirdOuterZone`, `exists_family_thirdExcess`
and the comparison of the second gauges with a common reference. -/
theorem IsThirdZone.thirdPairInputs (H : P.IsThirdZone W X Y w n j h ρ θb K b q s β Ω U)
    {V c : ℂ → Config N C.size} {A B : ℂ → Form1 N C.size}
    {F : ℂ → SecondEntryForms N C.size}
    {k u k₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {g v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {p d : Site C.size → ℝ}
    (hv : ρ.IsValid N C.L) (hn : ThirdPairFamilyNumbers P D' ρ h θb K b q p d)
    (hU : IsGField G P.U)
    (hreg : IsRegularIn P.lie D.toSeqDom (fun i ↦ ρ.reg i / 16) P.j
      (fun i ↦ C.toTorus (P.Ω i)) (C.toTorus P.I) (P.U.cast D.size_eq_N0))
    (hT : ∀ x ∈ P.I ∪ P.E, ∀ μ, (μ,x) ∈ bondsIn T)
    (hi : ∀ y ∈ Set.Icc (-1 : ℝ) 1, D'.IsCurrentMove P.lie T P.U
      (fun x ↦ b * oldLayerDecay C.L h (D'.toDomSeq.sc x))
      (B (y * Complex.I)) (k (y * Complex.I)) (c (y * Complex.I)))
    (ho : ∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
      P.Holds P.O P.dO ((V z).gauge g) (A z) (F z) ∧
      P.Holds P.Z P.dOZ ((V z).gauge g) (A z) (F z) ∧
      ∀ x ∈ P.E, unitNorm P.U (A z) (C.spacing P.h) x ≤ 2 * q)
    (heq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, EqOnBondsIn P.O (c (y * Complex.I))
      ((V (y * Complex.I)).gauge (u (y * Complex.I))))
    (hg : ∀ x, g x ∈ G.carrier)
    (hg₀ : ∀ x ∈ P.E, ∃ a ∈ G.complexified, ∃ l ∈ G.lieC, ‖(a : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ p x ∧ ‖l‖ ≤ d x ∧ g x = a * expU (Complex.I • l) * v x)
    (hu : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ P.E, ∃ a ∈ G.complexified,
      ‖(a : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ p x ∧ u (y * Complex.I) x = a * k₂ (y * Complex.I) x)
    (h₂ : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ P.E, ∃ l ∈ G.lieC,
      ‖l‖ ≤ d x ∧ k₂ (y * Complex.I) x = expU (Complex.I • l) * v x)
    (hai : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (∀ μ x, AnalyticAt ℂ (fun z ↦ B z μ x) (y * Complex.I)) ∧
      ∀ x, AnalyticAt ℂ (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hao : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (∀ μ x, AnalyticAt ℂ (fun z ↦ ((V z).gauge g μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
      (∀ a ∈ bondsIn P.O, AnalyticAt ℂ (fun z ↦ A z a.1 a.2) (y * Complex.I)) ∧
      SecondEntryForms.IsAnalyticOn P.O (fun z ↦ (F z).offDiag) (y * Complex.I) ∧
      ∀ x ∈ P.E, AnalyticAt ℂ (fun z ↦ (u z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hri : ∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, B x μ y ∈ G.lie) ∧ ∀ y, k x y ∈ G.carrier)
    (hro : ∀ᶠ x : ℝ in 𝓝 0, IsGField G ((V x).gauge g) ∧
      (∀ a ∈ bondsIn P.O, A x a.1 a.2 ∈ G.lie) ∧ (F x).offDiag.IsRealOn G P.O ∧
      ∀ y ∈ P.E, u x y ∈ G.carrier) :
    let L := fun z ↦ P.thirdPairValues (V z) (A z) (B z) (F z) (k z) (u z) g
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, P.Inputs (L (y * Complex.I))) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, P.AnalyticInputs L (y * Complex.I)) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x,
      AnalyticAt ℂ (fun z ↦ ((L z).Wo μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) ∧
      AnalyticAt ℂ (fun z ↦ ((L z).Wi μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
    (∀ᶠ x : ℝ in 𝓝 0, IsGField G (L x).Wo ∧ IsGField G (L x).Wi ∧ P.RealInputs (L x)) ∧
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
      EqOnBondsIn P.X (P.joined (L z)) ((c z).gauge (P.joinedGauge (L z) (k z) (u z) g)) := by
  intro L
  obtain ⟨_,_,_,_,nums,_⟩ := H.band
  let F₀ := SecondEntryForms.ofP (P.entry P.U)
  have hcast : F₀.cast D.size_eq_N0 = SecondEntryForms.ofP
      (Form1.cast D.size_eq_N0 (P.entry P.U)) := by
    refine SecondEntryForms.ext ?_ ?_ ?_
    · funext μ ν x
      obtain ⟨x,rfl⟩ := Site.cast_surjective D.size_eq_N0 x
      rw [SecondEntryForms.cast_K_apply_cast]
      rfl
    · funext x
      obtain ⟨x,rfl⟩ := Site.cast_surjective D.size_eq_N0 x
      rw [SecondEntryForms.cast_ψ_apply_cast]
      rfl
    · funext μ x
      obtain ⟨x,rfl⟩ := Site.cast_surjective D.size_eq_N0 x
      simp only [SecondEntryForms.cast_p_apply_cast, F₀, SecondEntryForms.ofP_p,
        Form1.cast_apply_cast]
  have hz : Form1.cast D.size_eq_N0 (0 : Form1 N C.size) = 0 := by
    funext μ x
    obtain ⟨x,rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    rw [Form1.cast_apply_cast]
    rfl
  have centre {Z} (hZ : Z ⊆ P.I) : P.Holds Z (fun _ ↦ 1 / 256) P.U 0 F₀ := by
    have hrZ := hreg.mono le_rfl (fun _ _ ↦ Set.Subset.rfl) (C.toScales.toTorus_mono hZ)
    have he := thirdCentreExplicit (β := P.β) P.complex hv hn.reg
      ((isGField_cast _).2 hU) hrZ
    unfold Holds ZoneRep
    rw [H.plaquette, H.form, H.coefficient, hcast, hz, entry, Form1.cast_current,
      ← D.aC_toSeqDom]
    exact he
  have fam {Z} (hZ : Z ⊆ P.I) := by
    have hF₀ : F₀.offDiag.IsRealOn G Z := by
      refine ⟨fun x μ ν _ ↦ ?_, fun _ _ ↦ G.zero_mem_lie,
        fun b _ ↦ current_mem_lie P.lie (C.spacing 0) hU b.1 b.2⟩
      by_cases h : μ = ν
      · rw [h, SecondEntryForms.offDiag_K_self]
        exact G.zero_mem_lie
      · rw [SecondEntryForms.offDiag_K_of_ne _ h]
        exact G.zero_mem_lie
    exact DomainSeq.innerFamilyExcess_decay (D := D') (β := P.β) nums.move.1 nums.move.2
      hU P.complex (fun x hx ↦ hT x (Finset.mem_union_left _ (hZ hx))) hi
      (fun y hy ↦ (hai y hy).1) (hri.mono fun _ h ↦ h.1) hF₀
  have inner {Z} (hZ : Z ⊆ P.I) {f : ℕ → ℝ} (hf : ∀ i, 1 / 64 ≤ f i)
      (y) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
      P.Holds Z f (L (y * Complex.I)).Wi (L (y * Complex.I)).Ai (L (y * Complex.I)).Fi := by
    refine P.innerOfExcess (Cα := ρ.Cα) (centre hZ) ((fam hZ).1 y hy).1 (hi y hy).mem_lieC
      (H.coefficient.symm ▸ hv.one_le_CJ) hv.one_le_Cα ?_ (fun _ ↦ by norm_num)
      (fun i _ ↦ le_trans (by norm_num) (hf i)) ?_ ?_
    · rw [H.plaquette, H.form]
      exact hv.ρ₀_le
    · intro i _
      rw [H.plaquette]
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hv.ρ₀_nonneg i)
        (by norm_num : (1:ℝ) / 256 ≤ 1)) (Real.sqrt_nonneg _)).trans (nums.small i).2
    · intro x hx i hil hxi
      obtain ⟨hle,hbound⟩ := hn.inner x (hZ hx) i hil (layerOf_mono _ _ hZ i hxi)
      obtain ⟨h₁,_,h₃⟩ := nums.inner i _ hle hbound
      refine ⟨hle,h₁,?_⟩
      rw [H.coefficient,H.plaquette]
      exact h₃.trans (mul_le_mul_of_nonneg_right (by linarith only [hf i]) (hv.ρ₀_nonneg i))
  have hE : P.E ⊆ P.O := by rw [H.transition]; exact Finset.inter_subset_left
  have quot := thirdCentreTransition (q := fun _ ↦ q) hg₀ hu h₂ hn.transition
  have inputs (y) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : P.Inputs (L (y * Complex.I)) := by
    obtain ⟨ho₁,ho₂,hle⟩ := ho y hy
    have hi₁ := inner (Finset.Subset.refl P.I) (f := P.d)
      (fun i ↦ by rw [H.target]; exact le_trans (by norm_num) ((nums.target i).1.trans (innerTarget_le_zoneTarget hv i))) y hy
    have hi₂ := inner P.left (f := P.dZ) (fun i ↦ by rw [H.common]) y hy
    refine inputs_of_currentMove (B := L (y * Complex.I)) (h := g) (k₂ := g)
      (d := fun _ ↦ 0) ho₁ hi₁ ho₂ hi₂ hE (fun x hx ↦ hT x (Finset.mem_union_right _ hx))
      hn.scale rfl hle nums.twist.2.1 ?_ ((heq y hy).mono hE)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (hi y hy) (quot y hy) ?_ ?_ ?_ ?_
    · rw [H.gradient]
      exact le_of_eq (by ring)
    · exact fun _ _ ↦ ⟨0, G.lie_subset_lieC G.zero_mem_lie, by simp, by simp [expU_zero]⟩
    · intro x hx
      have hl : 1 ≤ (C.L : ℝ) := Nat.one_le_cast.2 C.L_pos
      have hd : oldLayerDecay C.L h (D'.toDomSeq.sc x) ≤ 1 := by
        rw [oldLayerDecay, inv_le_one₀ (by positivity)]
        exact one_le_pow₀ hl
      rw [H.value]
      exact nums.transition _ _ _ (mul_nonneg nums.move.1 (oldLayerDecay_nonneg _ _ _))
        (mul_le_of_le_one_right nums.move.1 hd) nums.twist.1 le_rfl le_rfl nums.twist.1
    · rw [H.value]
      exact nums.twist.2.2.1
    · rw [H.value,H.radius]
      exact nums.twist.2.2.2
  have hiF := fam (Finset.Subset.refl P.I)
  refine ⟨inputs, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact analyticInputs_of_moves (h := g) (ki := k) (wo := u) (fun _ _ _ ↦ rfl)
      (fun x _ ↦ (hai y hy).2 x) (hao y hy).2.2.2 (hao y hy).2.1
      (fun a _ ↦ (hai y hy).1 a.1 a.2) (hao y hy).2.2.1 (hiF.1 y hy).2.2.2
  · intro y hy μ x
    exact ⟨(hao y hy).1 μ x, analyticAt_expMul (A := B) (U := fun _ ↦ P.U)
      ((hai y hy).1 μ x) analyticAt_const⟩
  · filter_upwards [hri,hro,hiF.2] with x hi' ho' hF
    refine ⟨ho'.1, expMul_mem_carrier _ hi'.1 hU, ?_⟩
    exact realInputs_of_moves (h := g) (k := k x) (w := u x) (fun _ _ ↦ rfl)
      (fun y _ ↦ hi'.2 y) ho'.2.2.2 (fun y _ ↦ hg y) ho'.2.1
      (fun a _ ↦ hi'.1 a.1 a.2) ho'.2.2.1 hF.2
  · intro y hy z
    exact (inputs y hy).joined_eq_gauge ((hiF.1 y hy).2.1.mono fun x hx ↦
      (mem_bondsIn.1 (hT x (Finset.mem_union_left _ hx) 0)).1) (heq y hy)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end CoreLean.WilsonLoop.ZoneSetup
