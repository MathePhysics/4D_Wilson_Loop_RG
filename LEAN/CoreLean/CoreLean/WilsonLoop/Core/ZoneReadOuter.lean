module

public import CoreLean.WilsonLoop.Core.ChangeOfBackground
public import CoreLean.WilsonLoop.Core.ThirdGluedOuter
public import CoreLean.WilsonLoop.Core.ZoneReadSegment

/-!
# The outer Hölder bound after changing the real field

Core `prop:third-pair`, `prop:membership-chain`. At zero the form of
the outer family gives the comparison logarithm. Transport to the
centre changes the increment by a term quadratic in the two sizes.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZoneSetup

open Lattices SeqDom SequenceAverages Transports LatticePaths LatticeKappa Blocks
  WalkLocal PairConcrete RetainedSmallField RetainedVariational RetainedGauge PairTerms

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}
  {R : ℕ} [NeZero R] {he : C.eM ≤ C.mT} {n : ℕ} {α : ℝ} {ρ : StepRadii}
  {O : Finset (Site C.size)} {U U₁ : Config N C.size}
  {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero N] in
/-- The size hypothesis of `zoneReadOuter` from the explicit
conditions, including the change of unit at neighbouring sites. -/
theorem zoneReadOuterSize (D : DomainSeq C.toScales C.eM he R)
    {Ω : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    {Y : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} (hY : Y = C.toScales.toTorus O)
    (h0 : Ω 0 = Set.univ)
    {A : Form1 N C.size} {β CJ : ℝ} {d r₀ r₁ τ : ℕ → ℝ}
    {V : Config N (SequenceAverages.N0 D.toSeqDom)}
    {J p : Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {ψ : Form0 N (SequenceAverages.N0 D.toSeqDom)}
    {K : Form2 N (SequenceAverages.N0 D.toSeqDom)}
    (h : ExplicitConditions D.toSeqDom G β Ω n Y d r₀ r₁ CJ V J
      (U.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 A) K ψ p)
    (hscale : ∀ i, ∀ x ∈ O, InLayer D.toSeqDom Ω n i (Site.cast D.size_eq_N0 x) →
      ∀ y ∈ O, d1 x y ≤ C.L ^ i → ∀ k, InLayer D.toSeqDom Ω n k (Site.cast D.size_eq_N0 y) →
      let a := C.spacing i / C.spacing k
      (a + a ^ 2) * (d k * r₁ k) ≤ τ i) :
    ∀ i, ∀ x ∈ O, InLayer D.toSeqDom Ω n i (Site.cast D.size_eq_N0 x) →
      ∀ y ∈ O, d1 x y ≤ C.L ^ i → (∀ j k, plaqCorners y j k ⊆ O) →
      unitNorm U A (C.spacing i) y ≤ τ i := by
  intro i x hx hi y hy hd hp
  obtain ⟨k,hk⟩ : ∃ k, InLayer D.toSeqDom Ω n k (y.cast D.size_eq_N0) :=
    (exists_inLayer (S := D.toSeqDom) (Ω := Ω) h0 n (y.cast D.size_eq_N0)).imp fun _ h ↦ h.1
  rw [hY] at h
  let a := C.spacing i / C.spacing k
  have hi₀ : 0 < C.spacing i := C.spacing_pos _
  have hk₀ : 0 < C.spacing k := C.spacing_pos _
  have ha : 0 ≤ a := (div_pos hi₀ hk₀).le
  have hdiv : a * C.spacing k = C.spacing i := div_mul_cancel₀ _ hk₀.ne'
  have hval (μ : Fin 4) : C.spacing k * ‖A μ y‖ ≤ d k * r₁ k := by
    let hb := plaqCorners_subset_iff.1 (hp μ μ)
    let hc := h.form_sup k _ hk μ ((cast_mem_bondsOf_fineSet_iff
      (D.ef_preimage_toTorus O)).2 (mem_bondsIn.2 ⟨hb.1,hb.2.1⟩))
    rwa [D.sp_toSeqDom,Form1.cast_apply_cast] at hc
  have hr : 0 ≤ d k * r₁ k := (mul_nonneg hk₀.le (norm_nonneg _)).trans (hval 0)
  refine le_trans ?_ (hscale i x hx hi y hy hd k hk)
  change _ ≤ (a + a ^ 2) * (d k * r₁ k)
  rw [add_mul]
  refine unitNorm_le_add (S := C.toScales) (U := U) (c := A) (x := y)
    hi₀.le (mul_nonneg ha hr) (mul_nonneg (sq_nonneg _) hr) (fun μ ↦ ?_) ?_
  · let hle := mul_le_mul_of_nonneg_left (hval μ) ha
    rwa [← mul_assoc,hdiv] at hle
  rintro ⟨μ,ν⟩
  let hgrad := h.form_grad k _ hk μ ν
    ((plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus O)).2 (hp μ ν))
  rw [D.sp_toSeqDom,D.aC_toSeqDom,gradU,Dfw_cast] at hgrad
  let hle := mul_le_mul_of_nonneg_left hgrad (sq_nonneg a)
  rwa [← mul_assoc,← mul_pow,hdiv] at hle

/-- A sufficient reserve for the outer chart before transferring it to
the centre. The input radius is `factor - raw` and the output radius
is `factor - room`. The two occurrences of the input radius account for
the form at the parameter and the form at zero. -/
theorem zoneReadOuter (D : DomainSeq C.toScales C.eM he R)
    {Ω : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    {Y : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} (hY : Y = C.toScales.toTorus O)
    {A : ℂ → Form1 N C.size} {raw room τ : ℕ → ℝ}
    (hv : ρ.IsValid N D.toSeqDom.L) (hU : IsGField G U) (hg : ∀ x, g x ∈ G.carrier)
    (heq : EqOnBondsIn O (U₁.gauge g⁻¹) (expMul (C.spacing 0 : ℂ) (A 0) U))
    (hα₁ : α < 1)
    (hn : ∀ i ≤ n, raw i ≤ ρ.factor .large n i ∧ τ i ≤ 1 / 128 ∧
      40 * ((ρ.factor .large n i - raw i) * ρ.ρ₁ i) + 7821 * τ i ^ 2 ≤
        (ρ.factor .large n i - room i) * ρ.ρ₁ i)
    (hs : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i, ∀ x ∈ O,
      InLayer D.toSeqDom Ω n i (Site.cast D.size_eq_N0 x) → ∀ p ∈ O, d1 x p ≤ C.L ^ i →
      (∀ j k, plaqCorners p j k ⊆ O) →
      unitNorm U (A (y * Complex.I)) (C.spacing i) p ≤ τ i)
    (hH : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D.toSeqDom α Ω n Y
      (fun i ↦ (ρ.factor .large n i - raw i) * ρ.ρ₁ i) (U.cast D.size_eq_N0)
      (Form1.cast D.size_eq_N0 (A (y * Complex.I)))) :
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D.toSeqDom α Ω n Y
      (fun i ↦ (ρ.factor .large n i - room i) * ρ.ρ₁ i) (U₁.cast D.size_eq_N0)
      (Form1.cast D.size_eq_N0 (AdF1 g (movedForm (C.spacing 0) (A (y * Complex.I)) (-(A 0))))) := by
  intro y hy
  let V := expMul (C.spacing 0 : ℂ) (A 0) U
  let B := movedForm (C.spacing 0) (A (y * Complex.I)) (-(A 0))
  have hUV : EqOnBondsIn O (V.gauge g) U₁ := by
    intro a ha
    unfold V
    rw [Config.gauge,← heq a ha,Config.gauge]
    simp [mul_assoc]
  refine zoneReadCongr (S := D.toSeqDom) (Ω := Ω) (J := Y) (j := n) (β := α)
    (A := Form1.cast D.size_eq_N0 (AdF1 g B)) (U := (V.gauge g).cast D.size_eq_N0)
    (r := fun i ↦ (ρ.factor .large n i - room i) * ρ.ρ₁ i)
    ?_ (zoneReadCastBonds (X := O) D hY hUV)
  rw [zoneReadCast (S := D.toSeqDom) D.size_eq_N0]
  intro i x hil μ ν z γ hall hne hd hγ
  rw [D.sp_toSeqDom, D.aC_toSeqDom]
  let ω := ((d1 x z : ℝ) / (C.L : ℝ) ^ i) ^ α
  let a := C.spacing i
  let t := τ i
  let f := (ρ.factor .large n i - raw i) * ρ.ρ₁ i
  have ht : t ≤ 1 / 128 := (hn i hil.le).2.1
  have ha : 0 < a := C.spacing_pos i
  have ha' : C.spacing 0 ≤ a := C.spacing_monotone (Nat.zero_le i)
  have hw : 0 ≤ ω := by unfold ω; positivity
  have hf : 0 ≤ f := mul_nonneg (sub_nonneg.2 (hn i hil.le).1) (hv.ρ₁_nonneg i)
  have hp (p) (h : d1 x p ≤ d1 x z) (j k) : plaqCorners p j k ⊆ O := by
    let hp' := hall p h j k
    rw [hY] at hp'
    exact (plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus O)).1 hp'
  have mem (p) (h : d1 x p ≤ d1 x z) : p ∈ O := hp p h μ ν (mem_plaqCorners_self _ _ _)
  have hx : d1 x x ≤ d1 x z := by simp [d1_self]
  have hsize (u) (hu : u ∈ Set.Icc (-1 : ℝ) 1) (p) (h : d1 x p ≤ d1 x z) :
      unitNorm U (A (u * Complex.I)) a p ≤ t :=
    hs u hu i x (mem x hx) hil p (mem p h) (h.trans hd) (hp p h)
  have inc (u) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
      a ^ 2 * gradIncrement U (A (u * Complex.I)) x z γ ≤ ω * f := by
    rw [gradIncrement, ← le_div_iff₀' (sq_pos_of_pos ha)]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg hw hf) (sq_nonneg _))).2 ?_
    intro jk
    let bound := (zoneReadCast (S := D.toSeqDom) (n := C.size) (j := n) (U := U)
      (F := A (u * Complex.I)) (α := α) (Ω := Ω) (Y := Y)
      (r := fun i ↦ (ρ.factor .large n i - raw i) * ρ.ρ₁ i)
      D.size_eq_N0).1 (hH u hu) i x hil jk.1 jk.2 z γ hall hne hd hγ
    rw [D.sp_toSeqDom, D.aC_toSeqDom] at bound
    exact (le_div_iff₀' (sq_pos_of_pos ha)).2 bound
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num,by norm_num⟩
  let size₀ := hsize 0 h0
  let inc₀ := inc 0 h0
  simp only [Complex.ofReal_zero,zero_mul] at size₀ inc₀
  have ht₀ : 0 ≤ t := (unitNorm_nonneg ha.le).trans (size₀ x hx)
  have sizeNeg (p) (h : d1 x p ≤ d1 x z) : unitNorm U (-(A 0)) a p ≤ t := by
    rw [unitNorm_neg]
    exact size₀ p h
  have sizeB (p) (h : d1 x p ≤ d1 x z) : unitNorm U B a p ≤ 3 * t := by
    refine (unitNorm_movedForm_le_one_add_mul (S := C.toScales) (s := t) hU ha'
      (ht.trans (by norm_num)) (hsize y hy p h) (sizeNeg p h)).trans ?_
    exact (mul_le_mul (show 1 + 64 * t ≤ 3 / 2 by linarith only [ht])
      (add_le_add (hsize y hy p h) (sizeNeg p h))
      (add_nonneg (unitNorm_nonneg ha.le) (unitNorm_nonneg ha.le)) (by norm_num)).trans_eq (by ring)
  have hd' : C.spacing 0 * d1 x z ≤ a := by
    change _ ≤ C.spacing i
    rw [C.spacing_eq_pow_mul i, mul_comm (C.spacing 0)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (C.spacing_pos _).le
  have hω : C.spacing 0 * d1 x z / a ≤ ω := by
    unfold a ω
    have hL : (0 : ℝ) < C.L := Nat.cast_pos.2 C.L_pos
    rw [C.spacing_eq_pow_mul i,mul_comm (C.spacing 0),mul_div_mul_right _ _ (C.spacing_pos 0).ne']
    exact Real.self_le_rpow_of_le_one (by positivity)
      ((div_le_one (by positivity)).2 (by exact_mod_cast hd)) hα₁.le
  let prod := sq_mul_gradIncrement_movedForm_le (S := C.toScales) (A := A (y * Complex.I))
    (A' := -(A 0)) (m := t) hU ha' ht hγ (hsize y hy) sizeNeg
  rw [gradIncrement_neg] at prod
  have bound : a ^ 2 * gradIncrement U B x z γ ≤
      20 * (ω * f + ω * f) + 7680 * t ^ 2 * ω :=
    prod.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (inc y hy) inc₀)
      (by norm_num)) (mul_le_mul_of_nonneg_left hω (by positivity)))
  let chg := sq_mul_abs_gradIncrement_expMul_sub_le (S := C.toScales) (A := A 0)
    (c := B) (a := a) (τ := t) (m := 3 * t) hU ha' (ht.trans (by norm_num)) hγ hd' size₀ sizeB
  have diff : a ^ 2 * gradIncrement V B x z γ - a ^ 2 * gradIncrement U B x z γ ≤
      47 * t * (3 * t) * ω := by
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
      (chg.trans (mul_le_mul_of_nonneg_left hω (by positivity)))
  refine (mul_le_mul_of_nonneg_left (norm_le_pi_norm
    (fun jk ↦ Ad ((V.gauge g).hol γ) (gradU (C.spacing 0 : ℂ) (V.gauge g) (AdF1 g B) jk z) -
      gradU (C.spacing 0 : ℂ) (V.gauge g) (AdF1 g B) jk x) (μ,ν)) (sq_nonneg _)).trans ?_
  change a ^ 2 * gradIncrement (V.gauge g) (AdF1 g B) x z γ ≤ ω * _
  rw [gradIncrement_gauge (u := g) (U := V) (c := B) (G.unitary _ (hg x)) hγ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hn i hil.le).2.2 hw)
  change _ ≤ ω * (40 * f + 7821 * t ^ 2)
  linarith only [diff,bound]

/-- The bound in the coordinates of `thirdCentreOuter`. The fixed
comparison form is the form at zero of the same representative.
The equality of configurations is `eq:third-pair` at the real centre. -/
theorem zoneReadOuterChart (D : DomainSeq C.toScales C.eM he R)
    {Ω : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    {Y : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} (hY : Y = C.toScales.toTorus O)
    (h0 : Ω 0 = Set.univ)
    {V : ℂ → Config N C.size} {F : ℂ → BaseForms N D.toSeqDom}
    {hG : G.LieInput} {β CJ : ℝ} {d r₀ r₁ raw room τ : ℕ → ℝ}
    (hv : ρ.IsValid N D.toSeqDom.L) (hU : IsGField G U) (hg : ∀ x, g x ∈ G.carrier)
    (heq : EqOnBondsIn O U₁ ((V 0).gauge g)) (hα : α < 1)
    (hn : ∀ i ≤ n, raw i ≤ ρ.factor .large n i ∧ τ i ≤ 1 / 128 ∧
      40 * ((ρ.factor .large n i - raw i) * ρ.ρ₁ i) + 7821 * τ i ^ 2 ≤
        (ρ.factor .large n i - room i) * ρ.ρ₁ i)
    (hscale : ∀ i, ∀ x ∈ O, InLayer D.toSeqDom Ω n i (Site.cast D.size_eq_N0 x) →
      ∀ y ∈ O, d1 x y ≤ C.L ^ i → ∀ k, InLayer D.toSeqDom Ω n k (Site.cast D.size_eq_N0 y) →
      let a := C.spacing i / C.spacing k
      (a + a ^ 2) * (d k * r₁ k) ≤ τ i)
    (hE : ∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
      ExplicitConditions D.toSeqDom G β Ω n Y d r₀ r₁ CJ ((V z).cast D.size_eq_N0)
        (current (aC D.toSeqDom) hG ((V z).cast D.size_eq_N0)) (U.cast D.size_eq_N0)
        (F z).A (F z).K (F z).ψ (F z).p)
    (hH : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D.toSeqDom α Ω n Y
      (fun i ↦ (ρ.factor .large n i - raw i) * ρ.ρ₁ i) (U.cast D.size_eq_N0)
      (F (y * Complex.I)).A) :
    let g' := fun x ↦ g (Site.cast D.size_eq_N0.symm x)
    let F' := fun z ↦ (F z).thirdChanged (U.cast D.size_eq_N0)
      ((U₁.gauge g⁻¹).cast D.size_eq_N0) (F 0).A g'
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D.toSeqDom α Ω n Y
      (fun i ↦ (ρ.factor .large n i - room i) * ρ.ρ₁ i) (U₁.cast D.size_eq_N0)
      (F' (y * Complex.I)).A := by
  intro g' F'
  let A := fun z ↦ Form1.cast D.size_eq_N0.symm (F z).A
  have eA (z) : Form1.cast D.size_eq_N0 (A z) = (F z).A := by
    unfold A
    rw [Form1.cast_cast,Form1.cast_rfl]
  have hzero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hE₀ : ExplicitConditions D.toSeqDom G β Ω n Y d r₀ r₁ CJ ((V 0).cast D.size_eq_N0)
      (current (aC D.toSeqDom) hG ((V 0).cast D.size_eq_N0)) (U.cast D.size_eq_N0)
      (Form1.cast D.size_eq_N0 (A 0)) (F 0).K (F 0).ψ (F 0).p := by
    rw [eA]
    simpa only [Complex.ofReal_zero,zero_mul] using hE 0 hzero
  have hm : EqOnBondsIn O (U₁.gauge g⁻¹) (expMul (C.spacing 0 : ℂ) (A 0) U) := by
    intro e he
    rw [hY] at hE₀
    let h := hE₀.rep e.1 _ ((cast_mem_bondsOf_fineSet_iff (D.ef_preimage_toTorus O)).2 he)
    rw [D.aC_toSeqDom, Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast] at h
    rw [Config.gauge,heq e he,Config.gauge,expMul,← h]
    simp [mul_assoc]
  have first (z) : Form1.cast D.size_eq_N0
      (AdF1 g (movedForm (C.spacing 0) (A z) (-(A 0)))) = (F' z).A := by
    funext μ x
    obtain ⟨y,rfl⟩ : ∃ y : Site C.size, y.cast D.size_eq_N0 = x := Site.cast_surjective D.size_eq_N0 x
    change _ = AdF1 g' (movedForm (a0 D.toSeqDom) (F z).A (-(F 0).A)) μ (y.cast D.size_eq_N0)
    rw [← eA z,← eA 0,D.a0_toSeqDom]
    simp only [Form1.cast_apply_cast,AdF1,g',Site.cast_symm_cast,movedForm_apply,Pi.neg_apply]
  intro y hy
  rw [← first]
  refine zoneReadOuter (Ω := Ω) (n := n) (O := O) (U := U) (U₁ := U₁) (g := g) (A := A)
    (raw := raw) (room := room) (τ := τ) (α := α) (ρ := ρ)
    D hY hv hU hg hm hα hn ?_ ?_ y hy
  · intro t ht
    let z := (t : ℂ) * Complex.I
    refine zoneReadOuterSize (Ω := Ω) (n := n) (O := O) (A := A z) (U := U)
      (G := G) (β := β) (CJ := CJ) (d := d) (r₀ := r₀) (r₁ := r₁) (τ := τ)
      (V := (V z).cast D.size_eq_N0) (J := current (aC D.toSeqDom) hG ((V z).cast D.size_eq_N0))
      (K := (F z).K) (ψ := (F z).ψ) (p := (F z).p) D hY h0 ?_ hscale
    rw [eA]
    exact hE t ht
  · intro t ht
    rw [eA]
    exact hH t ht

end CoreLean.WilsonLoop.ZoneSetup
