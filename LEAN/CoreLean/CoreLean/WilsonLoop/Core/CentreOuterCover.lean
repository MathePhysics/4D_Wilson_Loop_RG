module

public import CoreLean.WilsonLoop.Core.CentreOuterFamily
public import CoreLean.WilsonLoop.Core.ExplicitCover
public import CoreLean.WilsonLoop.Core.InnerNumbers

/-!
# The outer family over the real centre, far from the old region and in its shells

Core, `prop:third-pair`, `prop:membership-operation`: the family over the gauge field `U` of the argument is read over the real centre `U₁`. Where the old layer `i` is the layer of the argument, the change of
the centre is paid from the part `2^{-(n-i)}` of the room; the old region is far from these sites, and the excess decays. In the shells around the old region the argument has the layer `n > i`. Its bounds are smaller there
in the unit `a_i`, and a constant part of the radius is left.

* `CentreShellNumbers`: the conditions on the excess in the shells.
* `centreOuterCover`: the family over `U₁`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages Transports LatticePaths LatticeKappa Blocks WalkLocal PairConcrete RetainedSmallField RetainedVariational RetainedGauge PairTerms SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {R₀ : ℕ} [NeZero R₀] {he₀ : C.eM ≤ C.mT} {e R : ℕ} {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R}

/-- **The conditions on the excess of the real centre in the shells**: `m_i` bounds the excess with its first differences and `l_i` moreover the modulus of these, in the unit `a_i`. Both are fixed small multiples of the radii. -/
structure CentreShellNumbers (ρ : StepRadii) (n : ℕ) (m l : ℕ → ℝ) : Prop where
  size : ∀ i ≤ n, m i ∈ Set.Icc 0 (1 / 1024) ∧ 0 ≤ l i ∧ l i < 1 / 256
  plaquette : ∀ i ≤ n, 10 * m i ≤ ρ.ρ₀ i / 32
  form : ∀ i ≤ n, 10 * m i ≤ ρ.ρ₁ i / 32
  modulus : ∀ i ≤ n, 12600 * l i ≤ ρ.ρ₁ i / 16

/-- **The outer family over the real centre** (`prop:third-pair`, `prop:membership-operation`): a holomorphic family over `U` satisfies the explicit conditions and the Hölder bound of the radii `ρ.narrow σ` on `T`, and
those with the factor `1/8` on the shells `T₂`. Every site of `X` has its ball in `T₁` or in `T₂`. Then the family over `U₁` satisfies on `X` the conditions with the factors `c⁺_{n,i}` up to the reserve, and the Hölder bound. -/
theorem centreOuterCover (D₀ : DomainSeq C.toScales C.eM he₀ R₀) (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) {n : ℕ} {ρ : StepRadii} {σ β β' : ℝ} {m l m₂ l₂ room : ℕ → ℝ}
    (hρ : ρ.IsValid N D₀.toSeqDom.L) (hρβ : 0 < ρ.β) (hq : CentreOuterNumbers ρ σ n m l room) (hq₂ : CentreShellNumbers ρ n m₂ l₂) (hroom : ∀ i ≤ n, zoneReserve ρ n i ≤ room i ∧ room i ≤ 1 / 8)
    (hf : ∀ i ≤ n, 3 / 16 ≤ ρ.factor .large n i) (hsm : ∀ i, ρ.ρ₁ i ≤ 1 / 64 ∧ Real.sqrt N * ρ.ρ₀ i ≤ 1 / 512)
    {X T T₁ T₂ : Finset (Site C.size)} {Λ : ℕ → Finset (Site C.size)} {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {Y YT Y₂ : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    (hΩ : ∀ i, Ω i = C.toTorus (Λ i)) (hY : Y = C.toTorus X) (hYT : YT = C.toTorus T) (hY₂ : Y₂ = C.toTorus T₂) (hT₁ : T₁ ⊆ T) (hT₂ : T₂ ⊆ T) (hcov : IsNearCover C Λ n X T₁ T₂)
    {U U₁ : Config N C.size} {H : Form1 N C.size} {p : Site C.size → ℝ} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hN : 8 < SequenceAverages.N0 D₀.toSeqDom) (hβ : β ∈ Set.Icc 0 1) (hβ' : β' ≤ 1) (hΛ : Λ 0 = Finset.univ) (hanti : ∀ i < n, Λ (i + 1) ⊆ Λ i) (hn : n ≤ D₀.toSeqDom.k)
    (hs₀ : ∀ i ≤ n, Real.sqrt N * ((ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₀ i) ≤ 1 / 512) (hs₁ : ∀ i ≤ n, (ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₁ i ≤ 1 / 64)
    (hU : IsGField G U) (hU₁ : IsGField G U₁) (hg : ∀ x, g x ∈ G.carrier) (hH : ∀ b ∈ bondsIn T, H b.1 b.2 ∈ G.lie)
    (hm : EqOnBondsIn T (U₁.gauge g⁻¹) (expMul (C.spacing 0 : ℂ) H U)) (hp : ∀ x ∈ T, unitNorm U H (D.spacingAt x) x ≤ p x)
    -- the excess on all sites, far from the old region, and in its shells
    (hl₀ : ∀ x ∈ T, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) →
      i ≤ D.toDomSeq.sc x ∧ ∀ y ∈ T, dist (D₀.toSeqDom.ef (x.cast D₀.size_eq_N0)) (D₀.toSeqDom.ef (y.cast D₀.size_eq_N0)) ≤ C.spacing i → C.spacing i / D.spacingAt y * p y ≤ 1 / 1024)
    (hl₁ : ∀ x ∈ T₁, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) →
      ∀ y ∈ T₁, dist (D₀.toSeqDom.ef (x.cast D₀.size_eq_N0)) (D₀.toSeqDom.ef (y.cast D₀.size_eq_N0)) ≤ C.spacing i → C.spacing i / D.spacingAt y * p y ≤ m i)
    (hl₂ : ∀ x ∈ T₂, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) →
      ∀ y ∈ T₂, dist (D₀.toSeqDom.ef (x.cast D₀.size_eq_N0)) (D₀.toSeqDom.ef (y.cast D₀.size_eq_N0)) ≤ C.spacing i → C.spacing i / D.spacingAt y * p y ≤ m₂ i)
    (hlb₁ : ∀ x ∈ T₁, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) → IsLinkBound U (C.spacing i) i β' x H (l i))
    (hlb₂ : ∀ x ∈ T₂, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) → IsLinkBound U (C.spacing i) i β' x H (l₂ i))
    -- the family over `U`
    {W : ℂ → Config N (SequenceAverages.N0 D₀.toSeqDom)} {F : ℂ → BaseForms N D₀.toSeqDom}
    (hW : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hF : ∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := D₀.toSeqDom) YT F (y * Complex.I))
    (hr : ∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, W x μ y ∈ G.carrier) ∧ FormsReal (S := D₀.toSeqDom) G YT (F x))
    (hE : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions D₀.toSeqDom G β Ω n YT ((ρ.narrow σ).factor .large n) (ρ.narrow σ).ρ₀ (ρ.narrow σ).ρ₁ ρ.CJ (W (y * Complex.I))
      (current (aC D₀.toSeqDom) hG (W (y * Complex.I))) (U.cast D₀.size_eq_N0) (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p)
    (hE₂ : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions D₀.toSeqDom G β Ω n Y₂ (fun _ ↦ 1 / 8) ρ.ρ₀ ρ.ρ₁ ρ.CJ (W (y * Complex.I))
      (current (aC D₀.toSeqDom) hG (W (y * Complex.I))) (U.cast D₀.size_eq_N0) (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p)
    (hEH : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D₀.toSeqDom β' Ω n YT (fun i ↦ (ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₁ i) (U.cast D₀.size_eq_N0) (F (y * Complex.I)).A)
    (hEH₂ : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D₀.toSeqDom β' Ω n Y₂ (fun i ↦ 1 / 8 * ρ.ρ₁ i) (U.cast D₀.size_eq_N0) (F (y * Complex.I)).A)
    (hA : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ T, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) →
      ∀ x', d1 x x' ≤ C.L ^ i → (∀ κ l, plaqCorners x' κ l ⊆ T) → unitNorm U (Form1.cast D₀.size_eq_N0.symm (F (y * Complex.I)).A) (C.spacing i) x' ≤ 1 / 128) :
    let h₀ := fun x ↦ g (Site.cast D₀.size_eq_N0.symm x)
    let W' := fun z ↦ (W z).gauge h₀
    let F' := fun z ↦ (F z).thirdChanged (U.cast D₀.size_eq_N0) ((U₁.gauge g⁻¹).cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 H) h₀
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z ↦ (W' z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := D₀.toSeqDom) YT F' (y * Complex.I)) ∧
    (∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, W' x μ y ∈ G.carrier) ∧ FormsReal (S := D₀.toSeqDom) G YT (F' x)) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions D₀.toSeqDom G β Ω n Y (fun i ↦ ρ.factor .large n i - zoneReserve ρ n i) ρ.ρ₀ ρ.ρ₁ ρ.CJ (W' (y * Complex.I))
      (current (aC D₀.toSeqDom) hG (W' (y * Complex.I))) (U₁.cast D₀.size_eq_N0) (F' (y * Complex.I)).A (F' (y * Complex.I)).K (F' (y * Complex.I)).ψ (F' (y * Complex.I)).p) ∧
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D₀.toSeqDom β' Ω n Y (fun i ↦ ρ.factor .large n i * ρ.ρ₁ i) (U₁.cast D₀.size_eq_N0) (F' (y * Complex.I)).A := by
  intro h₀ W' F'
  have hCJ : 0 < ρ.CJ := zero_lt_one.trans_le hρ.one_le_CJ
  have hΩ₀ : Ω 0 = Set.univ := by rw [hΩ, hΛ]; exact C.toTorus_univ
  have hΩ' : ∀ i < n, Ω (i + 1) ⊆ Ω i := fun i hi ↦ by rw [hΩ, hΩ]; exact C.toTorus_mono (hanti i hi)
  have sub₁ : C.toTorus T₁ ⊆ YT := by rw [hYT]; exact C.toTorus_mono hT₁
  have hb₁ : bondsIn T₁ ⊆ bondsIn T := bondsIn_mono hT₁
  have hb₂ : bondsIn T₂ ⊆ bondsIn T := bondsIn_mono hT₂
  have hTT : ∀ {S₁ S₂ : Finset (Site C.size)}, S₁ ⊆ S₂ → ∀ {F₁ : ℂ → BaseForms N D₀.toSeqDom} {z : ℂ}, FormsAnalyticAt (S := D₀.toSeqDom) (C.toTorus S₂) F₁ z → FormsAnalyticAt (S := D₀.toSeqDom) (C.toTorus S₁) F₁ z :=
    fun hS _ _ h ↦ h.mono_set (C.toTorus_mono hS)
  have crude := thirdCentreOuter (D := D) (X := T) (j := n) (d := (ρ.narrow σ).factor .large n) (ρ₀ := (ρ.narrow σ).ρ₀) (ρ₁ := (ρ.narrow σ).ρ₁) (m := fun _ ↦ 1 / 1024) (CJ := ρ.CJ) (β := β) (Ω := Ω) (U := U) (U₁ := U₁)
    (H := H) (p := p) (g := g) (r := 0) (W := W) (F := F) D₀ hG hGc (ZoneSetup.zoneCubes D₀ T) hN hβ hΩ₀ hn hs₀ hs₁ hCJ hU₁ hg hH hm hp (fun _ _ ↦ ⟨by norm_num, le_rfl⟩) hl₀ hW
    (fun y hy ↦ hYT ▸ hF y hy) (hYT ▸ hr) (fun y hy ↦ hYT ▸ hE y hy)
  have far := centreOuterFamily (D := D) (X := T₁) (Y := C.toTorus T₁) (Ω := Ω) (U := U) (U₁ := U₁) (H := H) (p := p) (g := g) (r := 0) (W := W) (F := F) (β := β) (β' := β') (m := m) (l := l) (q := room)
    D₀ hG hGc hρ hρβ hq rfl (ZoneSetup.zoneCubes D₀ T₁) hN hβ hβ' hΩ₀ hΩ' hn hs₀ hs₁ hU hU₁ hg (fun b hb ↦ hH b (hb₁ hb)) (fun b hb ↦ hm b (hb₁ hb)) (fun x hx ↦ hp x (hT₁ hx))
    (fun x hx i hi ↦ ⟨(hl₀ x (hT₁ hx) i hi).1, hl₁ x hx i hi⟩) hlb₁ hW (fun y hy ↦ hTT hT₁ (hYT ▸ hF y hy)) (hr.mono fun _ hx ↦ ⟨hx.1, hx.2.mono_set sub₁⟩)
    (fun y hy ↦ (hE y hy).mono_products hβ.1 hΩ₀ hΩ' sub₁ (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hCJ.le)
    (fun y hy ↦ (hEH y hy).mono_set sub₁) (fun y hy x hx i hi x' hx' hc ↦ hA y hy x (hT₁ hx) i hi x' hx' fun κ l ↦ (hc κ l).trans hT₁)
  have shell := thirdCentreOuter (D := D) (X := T₂) (j := n) (d := fun _ ↦ 1 / 8) (ρ₀ := ρ.ρ₀) (ρ₁ := ρ.ρ₁) (m := m₂) (CJ := ρ.CJ) (β := β) (Ω := Ω) (U := U) (U₁ := U₁)
    (H := H) (p := p) (g := g) (r := 0) (W := W) (F := F) D₀ hG hGc (ZoneSetup.zoneCubes D₀ T₂) hN hβ hΩ₀ hn (fun i _ ↦ by rw [mul_left_comm]; linarith only [(hsm i).2])
    (fun i _ ↦ by linarith only [(hsm i).1]) hCJ hU₁ hg (fun b hb ↦ hH b (hb₂ hb)) (fun b hb ↦ hm b (hb₂ hb)) (fun x hx ↦ hp x (hT₂ hx)) (fun i hi ↦ (hq₂.size i hi).1)
    (fun x hx i hi ↦ ⟨(hl₀ x (hT₂ hx) i hi).1, hl₂ x hx i hi⟩) hW (fun y hy ↦ hTT hT₂ (hYT ▸ hF y hy)) (hr.mono fun _ hx ↦ ⟨hx.1, hx.2.mono_set (by rw [hYT]; exact C.toTorus_mono hT₂)⟩)
    (fun y hy ↦ hY₂ ▸ hE₂ y hy)
  refine ⟨crude.1, hYT ▸ crude.2.1, hYT ▸ crude.2.2.1, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · refine ExplicitConditions.of_cover (Λ := Λ) (X := X) (X₁ := T₁) (X₂ := T₂) (Y := Y) (Y₁ := C.toTorus T₁) (Y₂ := C.toTorus T₂) (j := n) (d₁ := fun i ↦ ρ.factor .large n i - room i) (d₂ := fun _ ↦ 5 / 32)
      (F := ⟨(F' (y * Complex.I)).K, (F' (y * Complex.I)).ψ, (F' (y * Complex.I)).p⟩) D₀ hΩ hY rfl rfl hΛ hρ.ρ₀_nonneg hρ.ρ₁_nonneg hCJ hcov
      (fun i hi ↦ ⟨by linarith only [hf i hi, (hroom i hi).2], sub_le_sub_left (hroom i hi).1 _⟩) (fun i hi ↦ ⟨by norm_num, by linarith only [hf i hi, (zoneReserve_mem (n := n) (C := C) hρ i).2]⟩) (far.2.2.2.1 y hy) ?_
    refine (shell.2.2.2 y hy).mono_products hβ.1 hΩ₀ hΩ' subset_rfl (fun i hi ↦ ?_) (fun i hi ↦ ?_) hCJ.le
    · linarith only [hq₂.plaquette i hi]
    · linarith only [hq₂.form i hi]
  · obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Form1 N C.size, A₀ = Form1.cast D₀.size_eq_N0.symm (F (y * Complex.I)).A := ⟨_, rfl⟩
    have hFA : (F (y * Complex.I)).A = Form1.cast D₀.size_eq_N0 A₀ := by rw [hA₀, Form1.cast_cast, Form1.cast_rfl]
    have hform : (F' (y * Complex.I)).A = Form1.cast D₀.size_eq_N0 (AdF1 g (movedForm (C.spacing 0) A₀ (-H))) := by
      change AdF1 h₀ (movedForm (a0 D₀.toSeqDom) (F (y * Complex.I)).A (-(Form1.cast D₀.size_eq_N0 H))) = _
      rw [hFA, D₀.a0_toSeqDom]
      funext μ x
      rw [Form1.cast_apply_eq]
      change Ad (g (x.cast D₀.size_eq_N0.symm)) (movedForm (C.spacing 0) (Form1.cast D₀.size_eq_N0 A₀) (-(Form1.cast D₀.size_eq_N0 H)) μ x) =
        Ad (g (x.cast D₀.size_eq_N0.symm)) (movedForm (C.spacing 0) A₀ (-H) μ (x.cast D₀.size_eq_N0.symm))
      rw [movedForm_apply, movedForm_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Form1.cast_apply_eq, Form1.cast_apply_eq]
    have shellH := centreOuterHolder (β := β') (n := n) (O := T₂) (Y := Y₂) (U := U) (U₁ := U₁) (g := g) (Ω := Ω) (A := A₀) (H := H) (h := fun i ↦ 1 / 8 * ρ.ρ₁ i) (l := l₂) D₀ hY₂ hU hg hβ'
      (fun b hb ↦ hm b (hb₂ hb)) (fun i ↦ mul_nonneg (by norm_num) (hρ.ρ₁_nonneg i)) (fun i hi ↦ (hq₂.size i hi).2.2)
      (fun i _ x hx hxi ↦ ⟨hlb₂ x hx i hxi, fun x' hx' hc ↦ hA₀ ▸ hA y hy x (hT₂ hx) i hxi x' hx' fun κ l ↦ (hc κ l).trans hT₂⟩) (hFA ▸ hEH₂ y hy)
    rw [← hform] at shellH
    refine HasHolderBound.of_cover (Λ := Λ) (X := X) (X₁ := T₁) (X₂ := T₂) (Y := Y) (Y₁ := C.toTorus T₁) (Y₂ := Y₂) (j := n) D₀ hΩ hY rfl hY₂ hcov (fun i hi ↦ ?_) (fun i hi ↦ ?_) (far.2.2.2.2 y hy) shellH
    · exact mul_le_mul_of_nonneg_right (sub_le_self _ ((zoneReserve_mem (n := n) (C := C) hρ i).1.trans (hroom i hi).1)) (hρ.ρ₁_nonneg i)
    · have h₁ : 600 * l₂ i * (1 + 20 * (1 / 8 * ρ.ρ₁ i)) ≤ 600 * l₂ i * 21 := mul_le_mul_of_nonneg_left (by linarith only [(hsm i).1]) (mul_nonneg (by norm_num) (hq₂.size i hi).2.1)
      have h₂ : 3 / 16 * ρ.ρ₁ i ≤ ρ.factor .large n i * ρ.ρ₁ i := mul_le_mul_of_nonneg_right (hf i hi) (hρ.ρ₁_nonneg i)
      linarith only [h₁, h₂, hq₂.modulus i hi]

end CoreLean.WilsonLoop

end
