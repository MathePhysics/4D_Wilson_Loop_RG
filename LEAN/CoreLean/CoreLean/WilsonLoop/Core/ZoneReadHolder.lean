module

public import CoreLean.WilsonLoop.Core.GluedFamily
public import CoreLean.WilsonLoop.Core.ThirdPairFamilyHolder
public import CoreLean.WilsonLoop.Core.ZoneHolder
public import CoreLean.WilsonLoop.Core.ZoneHolderCutoff

/-!
# First differences of the joined pair on the reading set

Core `prop:third-pair`, `prop:membership-chain`. Use the modulus in
the unit of the reading layer throughout the change of chart.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZoneSetup

open Lattices SeqDom SequenceAverages Transports LatticePaths LatticeKappa Blocks
  WalkLocal PairConcrete RetainedSmallField RetainedVariational RetainedGauge PairTerms

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {N : ℕ} [NeZero N] {G : GaugeGroup N}
  {P : ZoneSetup D G} {B : Values N C.size}
  {α M : ℝ} {ρ : StepRadii} {room T : ℕ → ℝ}

/-- The room in `prop:membership-chain` for a first difference on the
transition, where the outer form has the bound `(factor - room) ρ₁` of the region near the old one. Half pays for the inner increment, half for the error in
`zoneHolderGradient`. The bounds on `T` are in the old unit. -/
structure ZoneReadNumbers (P : ZoneSetup D G) (ρ : StepRadii) (M : ℝ)
    (room T : ℕ → ℝ) : Prop where
  /-- The common chart and the transition logarithm. -/
  size : 0 < M ∧ M ≤ 1 / 4096 ∧ P.c₀ ≤ M ∧ P.c ≤ M
  /-- Nonnegative radii after reserving the room. -/
  reserve : ∀ i ≤ P.j, room i ∈ Set.Icc 0 (ρ.factor .large P.j i)
  /-- Smallness for uniqueness on the two charts. -/
  factor : ∀ i ≤ P.j, P.d i ≤ 1
  /-- The cost of rescaling the two increments and the third difference. -/
  cost : ∀ i ≤ P.j, ∀ x ∈ layerOf P.Ω P.j P.X i, x ∈ P.E →
    let R := (C.spacing P.h / C.spacing i) ^ 2
    1 ≤ T i ∧ R * (ρ.factor .large P.j i * ρ.ρ₁ i) ≤ M * T i ∧
      500000 * M * (M + 2 * P.κ) * (3 + T i) ≤ R * (room i / 2 * ρ.ρ₁ i)

omit [NeZero N] in
/-- Reading a Hölder quotient before transporting the sites. -/
theorem zoneReadCast {S : SeqDom} {n j : ℕ} [NeZero n]
    (e : n = SequenceAverages.N0 S) {U : Config N n} {F : Form1 N n}
    {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {Y : Set (Tor (ellT S.L S.mT))} {r : ℕ → ℝ} :
    HasHolderBound S α Ω j Y r (U.cast e) (Form1.cast e F) ↔
    ∀ i (x : Site n), InLayer S Ω j i (x.cast e) → ∀ μ ν z γ,
      (∀ y : Site n, d1 x y ≤ d1 x z → ∀ κ l,
        PlaqIn (RetainedSmallField.fineSet S Y) κ l (y.cast e)) →
      x ≠ z → d1 x z ≤ S.L ^ i → IsShortest x z γ →
      sp S.L S.k i ^ 2 * ‖Ad (U.hol γ) (gradU (aC S) U F (μ,ν) z) -
        gradU (aC S) U F (μ,ν) x‖ ≤ ((d1 x z : ℝ) / (S.L : ℝ) ^ i) ^ α * r i := by
  subst e
  constructor
  · intro h i x hi μ ν z γ hp hne hd hγ
    let h' := h i x hi μ ν z γ hp hne hd hγ
    rwa [mul_left_comm, term_le_iff hne S.Lpos] at h'
  · intro h i x hi μ ν z γ hp hne hd hγ
    rw [mul_left_comm, term_le_iff hne S.Lpos]
    exact h i x hi μ ν z γ hp hne hd hγ

omit [NeZero N] in
private theorem zoneReadChart {Y : Finset (Site C.size)} {V : Config N C.size}
    {A : Form1 N C.size} {F : SecondEntryForms N C.size} {d : ℕ → ℝ}
    (h : P.Holds Y d V A F) (hd : ∀ i ≤ P.j, d i ≤ 1) :
    EqOnBondsIn Y V (expMul (C.spacing 0 : ℂ) A P.U) ∧
    ∀ a ∈ bondsIn Y, C.spacing 0 * ‖A a.1 a.2‖ ≤ 1 / 2 := by
  constructor
  · intro a ha
    let e := h.rep a.1 _ ((cast_mem_bondsOf_fineSet_iff (D.ef_preimage_toTorus Y)).2 ha)
    rwa [D.aC_toSeqDom, Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast] at e
  intro a ha
  obtain ⟨i,hi⟩ : ∃ i, InLayer D.toSeqDom (fun l ↦ C.toTorus (P.Ω l)) P.j i
      (a.2.cast D.size_eq_N0) :=
    (exists_inLayer (S := D.toSeqDom) (Ω := fun l ↦ C.toTorus (P.Ω l))
      (by rw [P.zero]; exact C.toTorus_univ) P.j (a.2.cast D.size_eq_N0)).imp fun _ h' ↦ h'.1
  let hs := h.form_sup i _ hi a.1 ((cast_mem_bondsOf_fineSet_iff (D.ef_preimage_toTorus Y)).2 ha)
  rw [D.sp_toSeqDom, Form1.cast_apply_cast] at hs
  exact (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le i)) (norm_nonneg _)).trans
    (hs.trans ((mul_le_of_le_one_left (P.small i).1 (hd i hi.le)).trans
      ((P.small i).2.trans (by norm_num))))

private theorem Inputs.zoneReadActive (H : P.Inputs B) (hU : IsGField G P.U)
    (he : P.E ⊆ P.O) (hcut : ZoneHolderCutoff C.toScales P.h (2 * P.κ) P.χ)
    (hk : 0 < 2 * P.κ ∧ 2 * P.κ ≤ 1)
    (hv : ρ.IsValid N D.toSeqDom.L) (hn : ZoneReadNumbers P ρ M room T)
    (hα : 0 < α) (hα₁ : α < 1)
    (hWi : B.Wi = expMul (C.spacing 0 : ℂ) B.Ai P.U)
    (hsize : ∀ y ∈ P.E, unitNorm P.U B.Ao (C.spacing P.h) y ≤ M ∧
      unitNorm P.U B.Ai (C.spacing P.h) y ≤ M)
    {i : ℕ} {x z : Site C.size} {γ : List (Bond C.size)} {μ ν : Fin 4}
    (hi : i ≤ P.j) (hl : x ∈ layerOf P.Ω P.j P.X i) (hih : i ≤ P.h)
    (hγ : IsShortest x z γ) (hne : x ≠ z) (hd : d1 x z ≤ C.L ^ i)
    (hE : ∀ y, d1 x y ≤ d1 x z → ∀ a b, plaqCorners y a b ⊆ P.E)
    (ho : C.spacing i ^ 2 * ‖Ad (P.U.hol γ) (gradU (C.spacing 0 : ℂ) P.U B.Ao (μ,ν) z) -
      gradU (C.spacing 0 : ℂ) P.U B.Ao (μ,ν) x‖ ≤
        ((d1 x z : ℝ) / (C.L : ℝ) ^ i) ^ α * ((ρ.factor .large P.j i - room i) * ρ.ρ₁ i))
    (hin : C.spacing i ^ 2 * ‖Ad (P.U.hol γ) (gradU (C.spacing 0 : ℂ) P.U B.Ai (μ,ν) z) -
      gradU (C.spacing 0 : ℂ) P.U B.Ai (μ,ν) x‖ ≤
        ((d1 x z : ℝ) / (C.L : ℝ) ^ i) ^ α * (room i / 2 * ρ.ρ₁ i)) :
    C.spacing i ^ 2 * ‖Ad (P.U.hol γ) (gradU (C.spacing 0 : ℂ) P.U (P.first B) (μ,ν) z) -
      gradU (C.spacing 0 : ℂ) P.U (P.first B) (μ,ν) x‖ ≤
        ((d1 x z : ℝ) / (C.L : ℝ) ^ i) ^ α * (ρ.factor .large P.j i * ρ.ρ₁ i) := by
  let q := 1 / (C.L : ℝ) ^ P.h
  let ω := ((d1 x z : ℝ) / (C.L : ℝ) ^ i) ^ α
  let R := (C.spacing P.h / C.spacing i) ^ 2
  let u := (ρ.factor .large P.j i - room i) * ρ.ρ₁ i
  let v := room i / 2 * ρ.ρ₁ i
  let a := ρ.factor .large P.j i * ρ.ρ₁ i
  have ha : 0 < C.spacing i := C.spacing_pos _
  have hh : 0 < C.spacing P.h := C.spacing_pos _
  have hR : 0 < R := by unfold R; positivity
  have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
  have h1 : 1 ≤ (C.L : ℝ) := Nat.one_le_cast.2 C.L_pos
  have hd1 : 1 ≤ (d1 x z : ℝ) := by exact_mod_cast d1_pos hne
  have hd0 : 0 ≤ (d1 x z : ℝ) / (C.L : ℝ) ^ i := by positivity
  have hd' : (d1 x z : ℝ) / (C.L : ℝ) ^ i ≤ 1 :=
    (div_le_one (by positivity)).2 (by exact_mod_cast hd)
  have hω : ω ≤ 1 := Real.rpow_le_one hd0 hd' hα.le
  have hw : (d1 x z : ℝ) * q ≤ ω := by
    rw [show q = 1 / (C.L : ℝ) ^ P.h from rfl, ← div_eq_mul_one_div]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ h1 hih)).trans (Real.self_le_rpow_of_le_one hd0 hd' hα₁.le)
  have hq : q ≤ ω := (le_mul_of_one_le_left (show 0 ≤ q by unfold q; positivity) hd1).trans hw
  have hmem (y) (hy : d1 x y ≤ d1 x z) : y ∈ P.E :=
    hE y hy μ ν (mem_plaqCorners_self _ _ _)
  let cost := hn.cost i hi x hl (hmem x (by simp [d1_self]))
  have hroom : 0 ≤ room i := (hn.reserve i hi).1
  have hr : 0 ≤ ρ.ρ₁ i := hv.ρ₁_nonneg _
  have hu : R * u ≤ M * T i := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sub_le_self _ hroom) hr) hR.le).trans cost.2.1
  have hv' : R * v ≤ M * T i := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((half_le_self hroom).trans (hn.reserve i hi).2) hr) hR.le).trans cost.2.1
  have scale {d t : ℝ} (h : C.spacing i ^ 2 * d ≤ ω * t) :
      C.spacing P.h ^ 2 * d ≤ ω * (R * t) := by
    rw [mul_left_comm ω R]
    exact (show C.spacing P.h ^ 2 * d = R * (C.spacing i ^ 2 * d) by unfold R; field_simp).le.trans
      (mul_le_mul_of_nonneg_left h hR.le)
  let out := zoneReadChart (P := P) H.outer (fun l _ ↦ (P.outer.factor l).2)
  let joined := zoneReadChart (P := P) H.pieces.2.1 hn.factor
  have hlog (y) (hy : y ∈ P.E) : expU (Complex.I • zoneLog P.E B.v y) = B.v y := by
    rw [zoneLog, ite_eq_left hy]
    exact expU_I_smul_logM ((H.close y hy).2.trans_le P.chart.1)
  have hg : EqOnBondsIn P.E (expMul (C.spacing 0 : ℂ) B.Ai P.U)
      ((expMul (C.spacing 0 : ℂ) B.Ao P.U).gauge fun y ↦ expU (Complex.I • zoneLog P.E B.v y)) := by
    intro b hb
    rw [← hWi, H.gauge b hb, Config.gauge, Config.gauge,
      hlog _ (mem_bondsIn.1 hb).1, hlog _ (mem_bondsIn.1 hb).2, out.1 b (bondsIn_mono he hb)]
  have hj : EqOnBondsIn P.E (expMul (C.spacing 0 : ℂ) (P.first B) P.U)
      ((expMul (C.spacing 0 : ℂ) B.Ao P.U).gauge (zoneTransition (P.exponentForm B))) := by
    intro b hb
    rw [← joined.1 b (bondsIn_mono he hb), H.joined_outer b (bondsIn_mono he hb),
      Config.gauge, Config.gauge, out.1 b (bondsIn_mono he hb)]
  let bound := zoneHolderGradient (S := C.toScales) (U := P.U) (q := q) (M := M)
    (κ := 2 * P.κ) (T := T i) (ω := ω) (μ := μ) (ν := ν) (h := P.h)
    (u := R * u) (v := R * v) (X := P.E) (A := B.Ao) (B := B.Ai) (J := P.first B)
    (l := zoneLog P.E B.v) (χ := P.χ) hU hγ rfl hq hw hω hn.size.1 hn.size.2.1
    hk.1 hk.2 cost.1 hu hv' hcut.toIsUnitCutoff
    (hcut.zoneThirdDiff (x := x) (z := z) (ω := ω) (q := q) rfl hw μ ν)
    hE (H.bounds.mono_const (c₀' := M) (c' := M) hn.size.2.2.1 hn.size.2.2.2)
    (fun y hy ↦ hsize y (hmem y hy)) (fun b hb ↦ joined.2 b (bondsIn_mono he hb))
    hg hj (scale ho) (scale hin)
  have heq : R * C.spacing i ^ 2 = C.spacing P.h ^ 2 := by unfold R; field_simp
  apply (mul_le_mul_iff_right₀ hR).1
  rw [← mul_assoc, heq, mul_left_comm R]
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ ω by unfold ω; positivity))
  have hv₀ : 0 ≤ R * v := mul_nonneg hR.le (mul_nonneg (div_nonneg hroom (by norm_num)) hr)
  exact (add_le_add (add_le_add le_rfl (mul_le_of_le_one_left hv₀ (P.gaugeCut.mem_Icc x).2))
    cost.2.2).trans_eq (show R * u + R * v + R * v = R * a by unfold u v a; ring)

/-- Sharp Hölder bound of the form of `eq:third-pair` in every
reading layer. The two alternatives off the transition use the inner
comparison and the outer chart respectively. On the transition the outer form has the smaller bound on `P.E`. -/
theorem Inputs.zoneReadHolder (H : P.Inputs B)
    {Ω : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    {X O V : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    (hΩ : ∀ i, Ω i = C.toScales.toTorus (P.Ω i))
    (hX : X = C.toScales.toTorus P.X) (hO : O = C.toScales.toTorus P.O) (hV : V = C.toScales.toTorus P.E)
    (he : P.E ⊆ P.O)
    (hcut : ZoneHolderCutoff C.toScales P.h (2 * P.κ) P.χ)
    (hk : 0 < 2 * P.κ ∧ 2 * P.κ ≤ 1)
    (hzone : ∀ i ≤ P.j, ∀ x ∈ layerOf P.Ω P.j Finset.univ i,
      ∀ y ∈ P.O, dinf x y ≤ C.L ^ i → ∀ z ∈ P.O, dinf z y ≤ 2 → P.χ z ≠ 0 →
      i ≤ P.h ∧ ∀ u ∈ P.O, dinf x u ≤ C.L ^ i + 2 → u ∈ P.E)
    (hv : ρ.IsValid N D.toSeqDom.L) (hn : ZoneReadNumbers P ρ M room T)
    (hα : 0 < α) (hα₁ : α < 1)
    (hWi : B.Wi = expMul (C.spacing 0 : ℂ) B.Ai P.U)
    (hsize : ∀ y ∈ P.E, unitNorm P.U B.Ao (C.spacing P.h) y ≤ M ∧
      unitNorm P.U B.Ai (C.spacing P.h) y ≤ M)
    {e R' : ℕ} {he' : e ≤ C.mT} [NeZero R'] {D' : DomainSeq C.toScales e he' R'}
    {Y : Finset (Site C.size)} {m : ℝ}
    (hrel : D'.HasRelativeComparison G Y P.U B.Ai m)
    (hRM : 4 * C.L ≤ R' * C.L ^ e) (hm : 0 ≤ m)
    (hs : 2 * relativeCost C.toScales α m ≤ 1 / 4194304)
    (hi : ∀ i ≤ P.j, ∀ x ∈ layerOf P.Ω P.j P.X i, x ∈ P.I ∪ P.E →
      D'.unitCube x ⊆ Y ∧ i ≤ D'.toDomSeq.sc x ∧
      C.spacing i / D'.spacingAt x * (320 * relativeCost C.toScales α m) ≤
        room i / 2 * ρ.ρ₁ i)
    (ho : HasHolderBound D.toSeqDom α Ω P.j O (fun i ↦ ρ.factor .large P.j i * ρ.ρ₁ i)
      (P.U.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 B.Ao))
    (hoE : HasHolderBound D.toSeqDom α Ω P.j V
      (fun i ↦ (ρ.factor .large P.j i - room i) * ρ.ρ₁ i)
      (P.U.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 B.Ao)) :
    HasHolderBound D.toSeqDom α Ω P.j X (fun i ↦ ρ.factor .large P.j i * ρ.ρ₁ i)
      (P.U.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 (P.joinedFirst B)) := by
  have hU : IsGField G P.U := (isGField_cast D.size_eq_N0).1 H.outer.real_mem
  rw [zoneReadCast (S := D.toSeqDom) D.size_eq_N0] at ho hoE ⊢
  simp only [D.sp_toSeqDom, D.aC_toSeqDom] at ho hoE ⊢
  intro i x hil μ ν z γ hall hne hd hγ
  have hx : d1 x x ≤ d1 x z := by simp [d1_self]
  have hp (y) (hy : d1 x y ≤ d1 x z) (j k) : plaqCorners y j k ⊆ P.X := by
    let h := hall y hy j k
    rw [hX] at h
    exact (plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus P.X)).1 h
  have hxX : x ∈ P.X := hp x hx μ ν (mem_plaqCorners_self _ _ _)
  have hil' : InLayer D.toSeqDom (fun i ↦ C.toTorus (P.Ω i)) P.j i (x.cast D.size_eq_N0) :=
    (funext hΩ) ▸ hil
  let lay := (D.inLayer_toTorus_iff hxX).1 hil'
  have hij : i ≤ P.j := lay.1
  have hl : x ∈ layerOf P.Ω P.j P.X i := lay.2
  let ω := ((d1 x z : ℝ) / (C.L : ℝ) ^ i) ^ α
  have hw : 0 ≤ ω := by unfold ω; positivity
  have hin (hxi : x ∈ P.I ∪ P.E) :
      C.spacing i ^ 2 * ‖Ad (P.U.hol γ) (gradU (C.spacing 0 : ℂ) P.U B.Ai (μ,ν) z) -
        gradU (C.spacing 0 : ℂ) P.U B.Ai (μ,ν) x‖ ≤ ω * (room i / 2 * ρ.ρ₁ i) := by
    let h := hi i hij x hl hxi
    let link := thirdPairInnerBound (D' := D') (T := Y) (U := P.U) (A := B.Ai)
      (i := i) (x := x) (α := α) (t := room i / 2 * ρ.ρ₁ i)
      hrel hRM hm hα hα₁ hs hU h.1 h.2.1 h.2.2
    let hle := link.2 z hd γ hγ
    rw [← sq, mul_comm (room i / 2 * ρ.ρ₁ i)] at hle
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm
      (fun r ↦ Ad (P.U.hol γ) (gradU (C.spacing 0 : ℂ) P.U B.Ai r z) -
        gradU (C.spacing 0 : ℂ) P.U B.Ai r x) (μ,ν)) (sq_nonneg _)).trans hle
  let hj := zoneReadChart (P := P) H.joined_explicit hn.factor
  have grad {Z : Finset (Site C.size)} {V : Config N C.size} {A : Form1 N C.size}
      (hr : EqOnBondsIn Z V (expMul (C.spacing 0 : ℂ) A P.U) ∧
        ∀ a ∈ bondsIn Z, C.spacing 0 * ‖A a.1 a.2‖ ≤ 1 / 2)
      (y) (hy : d1 x y ≤ d1 x z) (hp' : plaqCorners y μ ν ⊆ Z)
      (heq : EqOnBondsIn (plaqCorners y μ ν) (P.joined B) V) :
      gradU (C.spacing 0 : ℂ) P.U (P.joinedFirst B) (μ,ν) y =
        gradU (C.spacing 0 : ℂ) P.U A (μ,ν) y := by
    have eq (a) (ha : a ∈ bondsIn (plaqCorners y μ ν)) :
        P.joinedFirst B a.1 a.2 = A a.1 a.2 := by
      have hx' : a ∈ bondsIn P.X := bondsIn_mono (hp y hy μ ν) ha
      have hz' : a ∈ bondsIn Z := bondsIn_mono hp' ha
      exact eq_of_expU_I_smul_eq (C.spacing_pos 0) (hj.2 a hx') (hr.2 a hz')
        (mul_right_cancel (((hj.1 a hx').symm.trans (heq a ha)).trans (hr.1 a hz')))
    let hc := plaqCorners_subset_iff.1 (Finset.Subset.refl (plaqCorners y μ ν))
    rw [gradU,gradU,Dfw,Dfw,eq (ν,y) (mem_bondsIn.2 ⟨hc.1,hc.2.2.1⟩),
      eq (ν,y + unit _ μ) (mem_bondsIn.2 ⟨hc.2.1,hc.2.2.2⟩)]
  have near (y) (hy : d1 x y ≤ d1 x z) (j k) (v) (hv' : v ∈ plaqCorners y j k) :
      dinf x v ≤ C.L ^ i + 2 :=
    (dinf_triangle x y v).trans (Nat.add_le_add ((dinf_le_d1 _ _).trans (hy.trans hd))
      ((dinf_comm _ _).trans_le (dinf_le_two_of_mem_plaqCorners hv')))
  have cover : (∀ y, d1 x y ≤ d1 x z → plaqCorners y μ ν ⊆ P.I) ∨
      ∀ y, d1 x y ≤ d1 x z → ∀ j k, plaqCorners y j k ⊆ P.O := by
    have nb (y) (hy : d1 x y ≤ d1 x z) (j k) :
        plaqCorners y j k ⊆ siteNbhd {x} (C.L ^ i + 2) :=
      fun v hv' ↦ mem_siteNbhd.2 ⟨x,Finset.mem_singleton_self x,
        (dinf_comm _ _).trans_le (near y hy j k v hv')⟩
    rcases P.cover x hxX i hij hl with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · exact .inl fun y hy v hv' ↦ h v (hp y hy μ ν hv') (nb y hy μ ν hv')
    · exact .inr fun y hy j k v hv' ↦ h v (hp y hy j k hv') (nb y hy j k hv')
    · exact .inl fun y hy ↦ (nb y hy μ ν).trans (h.trans P.left)
  rcases cover with inside | outside
  · let hi' := zoneReadChart (P := P) H.pieces.1 hn.factor
    rw [grad hi' z le_rfl (inside z le_rfl) (fun _ _ ↦ rfl),
      grad hi' x hx (inside x hx) (fun _ _ ↦ rfl)]
    exact (hin (Finset.mem_union_left _ (inside x hx (mem_plaqCorners_self _ _ _)))).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((half_le_self (hn.reserve i hij).1).trans (hn.reserve i hij).2) (hv.ρ₁_nonneg i)) hw)
  let outer := ho i x hil μ ν z γ (fun y hy j k ↦ by
    rw [hO]
    exact (plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus P.O)).2 (outside y hy j k)) hne hd hγ
  by_cases hz : ∀ y, d1 x y ≤ d1 x z → ∀ v ∈ plaqCorners y μ ν, P.χ v = 0
  · have eq (y) (hy : d1 x y ≤ d1 x z) :
        EqOnBondsIn (plaqCorners y μ ν) (P.joined B) B.Wo :=
      fun a ha ↦ H.joined_outside (b := a) (bondsIn_mono (outside y hy μ ν) ha)
        (hz y hy _ (mem_bondsIn.1 ha).1) (hz y hy _ (mem_bondsIn.1 ha).2)
    let ha := zoneReadChart (P := P) H.outer (fun l _ ↦ (P.outer.factor l).2)
    rw [grad ha z le_rfl (outside z le_rfl μ ν) (eq z le_rfl),
      grad ha x hx (outside x hx μ ν) (eq x hx)]
    exact outer
  push Not at hz
  obtain ⟨y,hy,v,hv',hnz⟩ : ∃ y, d1 x y ≤ d1 x z ∧ ∃ v ∈ plaqCorners y μ ν, P.χ v ≠ 0 := hz
  let active := hzone i hij x (layerOf_mono _ _ (Finset.subset_univ _) _ hl)
    y (outside y hy μ ν (mem_plaqCorners_self _ _ _)) ((dinf_le_d1 x y).trans (hy.trans hd))
    v (outside y hy μ ν hv') (dinf_le_two_of_mem_plaqCorners hv') hnz
  have hE (p) (hp' : d1 x p ≤ d1 x z) (j k) : plaqCorners p j k ⊆ P.E :=
    fun a ha ↦ active.2 a (outside p hp' j k ha) (near p hp' j k a ha)
  let outerE := hoE i x hil μ ν z γ (fun y hy j k ↦ by
    rw [hV]
    exact (plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus P.E)).2 (hE y hy j k)) hne hd hγ
  let hout := zoneReadChart (P := P) H.pieces.2.1 hn.factor
  rw [grad hout z le_rfl (outside z le_rfl μ ν) (fun _ _ ↦ rfl),
    grad hout x hx (outside x hx μ ν) (fun _ _ ↦ rfl)]
  exact H.zoneReadActive (ρ := ρ) (M := M) (room := room) (T := T) (α := α)
    (i := i) (μ := μ) (ν := ν) (x := x) (z := z) (γ := γ)
    hU he hcut hk hv hn hα hα₁ hWi hsize hij hl active.1 hγ hne hd hE outerE
    (hin (Finset.mem_union_right _ (hE x hx μ ν (mem_plaqCorners_self _ _ _))))

end CoreLean.WilsonLoop.ZoneSetup
