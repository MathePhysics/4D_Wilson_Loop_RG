module

public import CoreLean.ParamLocR
public import CoreLean.WilsonLoop.Core.ComplexGaugeTransformField
public import CoreLean.WilsonLoop.Core.EvalPairAgree
public import CoreLean.WilsonLoop.Core.ExplicitConditionsBridge
public import CoreLean.WilsonLoop.Core.ExplicitRestrict
public import CoreLean.WilsonLoop.Core.MembershipTwist
public import CoreLean.WilsonLoop.Core.SequenceOperatorsCast
public import CoreLean.WilsonLoop.Core.SpaceStabilityBridge
public import CoreLean.WilsonLoop.Core.ZoneCutoff

/-!
# The representation after the change of gauge in the zone

Core `eq:third-zone-field`, `lem:membership-twist` and `prop:membership-chain`. The same
formulae apply on the outer domain and on the smaller overlap used to join the forms.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators Transports LatticePaths LatticeKappa Blocks
  WalkLocal PairConcrete

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq C.toScales C.eM he R) {N : ℕ} {G : GaugeGroup N}
  {Ω : ℕ → Finset (Site C.size)} {j h : ℕ} {X Y E : Finset (Site C.size)}
  {U W : Config N C.size} {A J : Form1 N C.size} {F : SecondEntryForms N C.size}
  {l : Form0 N C.size} {χ : Site C.size → ℝ} {β CJ c₀ c κ : ℝ} {d d' ρ₀ ρ₁ m : ℕ → ℝ}

/-- The explicit conditions on a set of sites, transported to the sequence of domains. -/
abbrev ZoneRep (G : GaugeGroup N) (β : ℝ) (Ω : ℕ → Finset (Site C.size)) (j : ℕ)
    (X : Finset (Site C.size)) (d ρ₀ ρ₁ : ℕ → ℝ) (CJ : ℝ) (W : Config N C.size)
    (J : Form1 N C.size) (U : Config N C.size) (A : Form1 N C.size)
    (F : SecondEntryForms N C.size) : Prop :=
  ExplicitConditions D.toSeqDom G β (fun i ↦ C.toTorus (Ω i)) j (C.toTorus X) d ρ₀ ρ₁ CJ
    (W.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 J) (U.cast D.size_eq_N0)
    (Form1.cast D.size_eq_N0 A) (F.cast D.size_eq_N0).K (F.cast D.size_eq_N0).ψ
    (F.cast D.size_eq_N0).p

/-- The two fine steps allow for all four corners, including a repeated direction.
The layer centre may be outside the domain, as in `TwistSize`. -/
def ZoneRoom (C : CubeSystem) (Ω : ℕ → Finset (Site C.size)) (j h : ℕ)
    (X E : Finset (Site C.size)) (χ : Site C.size → ℝ) (c₀ c κ : ℝ) (m : ℕ → ℝ) : Prop :=
  ∀ i ≤ j, ∀ x ∈ layerOf Ω j Finset.univ i, ∀ y ∈ X, dinf x y ≤ C.L ^ i →
    (∀ z ∈ X, dinf z y ≤ 2 → χ z = 0) ∨
    ((∀ z ∈ X, dinf z y ≤ 2 → z ∈ E) ∧ c₀ ≤ m i ∧
      C.spacing i * (c + 2 * κ * c + κ * c₀) ≤ C.spacing h * m i ∧
      C.spacing i ^ 2 * (c + 2 * κ * c + κ * c₀) ≤ C.spacing h ^ 2 * m i)

/-- Near a site of `X` the cut-off `χ` vanishes, or the sites read by the conditions at this site lie in the zone `E`. -/
def ZoneNear (C : CubeSystem) (Ω : ℕ → Finset (Site C.size)) (j : ℕ) (X E : Finset (Site C.size)) (χ : Site C.size → ℝ) : Prop :=
  ∀ i ≤ j, ∀ x ∈ layerOf Ω j Finset.univ i, x ∈ X → (∀ z ∈ X, dinf x z ≤ C.L ^ i + 2 → χ z = 0) ∨ ∀ z ∈ X, dinf x z ≤ C.L ^ i + 2 → z ∈ E

/-- The zone contains the sites near the support of the cut-off, if the layers which meet it have at most the scale `h` and the support has the distance `4a_h` from its boundary. -/
theorem ZoneNear.of_support {Ω : ℕ → Finset (Site C.size)} {j h s t : ℕ} {X W : Finset (Site C.size)} {χ : Site C.size → ℝ} (hh : 2 ≤ C.L ^ h)
    (hs : ∀ z, χ z ≠ 0 → z ∈ siteNbhd W s) (ht : s + 4 * C.L ^ h ≤ t)
    (hb : ∀ i ≤ j, ∀ x ∈ layerOf Ω j Finset.univ i, ∀ y ∈ X ∩ siteNbhd W t, dinf x y ≤ C.L ^ i + 2 → i ≤ h) : ZoneNear C Ω j X (X ∩ siteNbhd W t) χ := by
  intro i hi x hx _
  by_cases h₀ : ∀ z ∈ X, dinf x z ≤ C.L ^ i + 2 → χ z = 0
  · exact .inl h₀
  push Not at h₀
  obtain ⟨z, hz, hxz, hn⟩ : ∃ z ∈ X, dinf x z ≤ C.L ^ i + 2 ∧ χ z ≠ 0 := h₀
  have hzs : z ∈ siteNbhd W s := hs z hn
  have hih : i ≤ h := hb i hi x hx z (Finset.mem_inter.2 ⟨hz, siteNbhd_mono (Finset.Subset.refl W) (show s ≤ t by omega) hzs⟩) hxz
  have hpow : C.L ^ i ≤ C.L ^ h := Nat.pow_le_pow_right C.L_pos hih
  refine .inr fun u hu hxu ↦ Finset.mem_inter.2 ⟨hu, siteNbhd_mono (Finset.Subset.refl W) ht (siteNbhd_siteNbhd_subset W _ _ (mem_siteNbhd.2 ⟨z, hzs, ?_⟩))⟩
  rw [dinf_comm] at hxu
  exact (dinf_triangle u x z).trans (by omega)

private theorem zoneGrad {n n' : ℕ} (e : n = n') (a : ℂ) (U : Config N n) (l : Form0 N n)
    (μ ν : Fin 4) (x : Site n) :
    gradU a (U.cast e) (D0 a (U.cast e) (Form0.castₗ e l)) (μ,ν) (x.cast e) =
      Dfw a U μ (D0 a U l ν) x := by
  subst e
  rfl

/-- The hypothesis of `lem:membership-twist` for the cut-off of the transition logarithm. -/
theorem ZoneRoom.twistSize (hr : ZoneRoom C Ω j h X E χ c₀ c κ m)
    (hχ : IsUnitCutoff C.toScales h κ χ) (hc : 0 ≤ c) (hm : ∀ i, 0 ≤ m i)
    (hl : HasTwistBoundsOn (C.spacing 0) (C.spacing h) U E E c₀ c l) (hY : Y ⊆ X) :
    TwistSize (S := D.toSeqDom) (C.toTorus Y) (fun i ↦ C.toTorus (Ω i)) j (U.cast D.size_eq_N0)
      (Form0.castₗ D.size_eq_N0 (hmul χ l)) m := by
  intro i x hx y hy hd
  obtain ⟨x,rfl⟩ := Site.cast_surjective D.size_eq_N0 x
  obtain ⟨y,rfl⟩ := Site.cast_surjective D.size_eq_N0 y
  have hY' := D.ef_preimage_toTorus Y
  have hy' : y ∈ Y := Site.cast_mem_image_cast.1 ((Set.ext_iff.1 hY' _).1 hy)
  have hi := (D.inLayer_toTorus_iff (Ω := Ω) (Finset.mem_univ x)).1 hx
  rw [WalkFamilies.dist_ef_eq, dinf_cast, D.a0_toSeqDom, D.sp_toSeqDom,
    C.spacing_eq_pow_mul i] at hd
  have hxy : dinf x y ≤ C.L ^ i := by
    exact_mod_cast (le_of_mul_le_mul_right hd (C.spacing_pos 0))
  have hloc := hr i hi.1 x hi.2 y (hY hy') hxy
  have hstep (μ : Fin 4) : dinf (y + unit _ μ) y ≤ 2 := (dinf_add_unit y μ).trans (by decide)
  have htwo (μ ν : Fin 4) : dinf (y + unit _ μ + unit _ ν) y ≤ 2 :=
    (dinf_triangle _ (y + unit _ μ) _).trans
      (Nat.add_le_add (dinf_add_unit _ _) (dinf_add_unit _ _))
  have hz : dinf y y ≤ 2 := by simp
  have hh := hl.zoneProduct hχ hc
  have hb : HasTwistBoundsOn (C.spacing 0) (C.spacing i) U Y {y} (m i) (m i) (hmul χ l) := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz'
      change z = y at hz'
      subst z
      rcases hloc with ho | ⟨he',hsc,-⟩
      · simpa [hmul, ho _ (hY hy') hz] using hm i
      · exact (hh.norm_le _ (he' _ (hY hy') hz)).trans hsc
    · rintro ⟨ν,z⟩ hB hz'
      change z = y at hz'
      subst z
      obtain ⟨h₀,hν⟩ := mem_bondsIn.1 hB
      rcases hloc with ho | ⟨he',-,hsc,-⟩
      · simpa [D0, Dfw, hmul, ho _ (hY h₀) hz, ho _ (hY hν) (hstep ν), Ad] using hm i
      · have hb' := hh.mul_norm_D0_le (ν,_) (mem_bondsIn.2
          ⟨he' _ (hY h₀) hz, he' _ (hY hν) (hstep ν)⟩) (he' _ (hY h₀) hz)
        apply le_of_mul_le_mul_left _ (C.spacing_pos h)
        rw [mul_left_comm]
        exact (mul_le_mul_of_nonneg_left hb' (C.spacing_pos i).le).trans hsc
    · intro z hz'
      change z = y at hz'
      subst z
      intro μ ν hp
      obtain ⟨h₀,hμ,hν,h₂⟩ := plaqCorners_subset_iff.1 hp
      rcases hloc with ho | ⟨he',-,-,hsc⟩
      · simpa [D0, Dfw, hmul, ho _ (hY h₀) hz, ho _ (hY hν) (hstep ν),
          ho _ (hY hμ) (hstep μ), ho _ (hY h₂) (htwo μ ν), Ad] using hm i
      · have hp' := hh.mul_norm_grad_le _ (he' _ (hY h₀) hz) μ ν (plaqCorners_subset_iff.2
          ⟨he' _ (hY h₀) hz, he' _ (hY hμ) (hstep μ), he' _ (hY hν) (hstep ν),
            he' _ (hY h₂) (htwo μ ν)⟩)
        apply le_of_mul_le_mul_left _ (pow_pos (C.spacing_pos h) 2)
        rw [mul_left_comm]
        exact (mul_le_mul_of_nonneg_left hp' (sq_nonneg _)).trans hsc
  rw [Form0.castₗ_apply_cast, D.sp_toSeqDom, D.aC_toSeqDom]
  refine ⟨hb.norm_le y rfl, fun ν hB ↦ ?_, fun μ ν hp ↦ ?_⟩
  · rw [D0_castₗ_apply_cast]
    exact hb.mul_norm_D0_le (ν,y) ((cast_mem_bondsOf_fineSet_iff hY').1 hB) rfl
  · rw [zoneGrad]
    exact hb.mul_norm_grad_le y rfl μ ν ((plaqIn_fineSet_cast_iff hY').1 hp)

section Formulae

variable {n : ℕ}

/-- The transformation in `eq:third-zone-field`, in the direction from outer to inner. -/
def zoneTransition (u : Form0 N n) (x : Site n) : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  expU (Complex.I • u x)

/-- The first form of `lem:membership-twist` over the unchanged gauge field. -/
def twistedFirst (a : ℝ) (W : Config N n) (u : Form0 N n) (A : Form1 N n) : Form1 N n :=
  movedForm a (twistField a W u) A

/-- The second entry of `lem:membership-twist`, with the remainder fixed by the current. -/
def twistedSecond (a : ℝ) (U : Config N n) (u : Form0 N n) (J : Form1 N n)
    (F : SecondEntryForms N n) : SecondEntryForms N n :=
  let K := fun μ ν x ↦ Ad (zoneTransition u x) (F.K μ ν x)
  let ψ := AdF0 (zoneTransition u) F.ψ
  ⟨K, ψ, fun μ x ↦ Ad (zoneTransition u x) (J μ x) - Ds2 (a : ℂ) U K μ x - D0 (a : ℂ) U ψ μ x⟩

private theorem zoneCast {n' : ℕ} (e : n = n') (a : ℝ) (W U : Config N n)
    (l : Form0 N n) (A J : Form1 N n) (F : SecondEntryForms N n) :
    (W.gauge (zoneTransition l)).cast e = (W.cast e).gauge (zoneTransition (Form0.castₗ e l)) ∧
    Form1.cast e (AdF1 (zoneTransition l) J) =
      AdF1 (zoneTransition (Form0.castₗ e l)) (Form1.cast e J) ∧
    Form1.cast e (twistedFirst a W l A) =
      twistedFirst a (W.cast e) (Form0.castₗ e l) (Form1.cast e A) ∧
    (twistedSecond a U l J F).cast e =
      twistedSecond a (U.cast e) (Form0.castₗ e l) (Form1.cast e J) (F.cast e) := by
  subst e
  exact ⟨rfl,rfl,rfl,rfl⟩

end Formulae

/-- The explicit conditions with prescribed final factors, for both uses of the outer
representation in `prop:membership-chain`. -/
theorem ZoneRep.zoneTwist [NeZero N] (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    {k : ℕ} (hX : RetainedSmallField.IsCubeUnion D.toSeqDom
      (((2 * k + 1 : ℕ) : ℝ) * a0 D.toSeqDom) (C.toTorus X))
    (hN : 8 < SequenceAverages.N0 D.toSeqDom) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hΩ : Ω 0 = Finset.univ) (hanti : ∀ i < j, Ω (i + 1) ⊆ Ω i) (hj : j ≤ D.toSeqDom.k)
    (hd : ∀ i, d i ∈ Set.Icc 0 1) (h₀ : ∀ i, 0 ≤ ρ₀ i)
    (h₁ : ∀ i, ρ₁ i ∈ Set.Icc 0 (1 / 64)) (hCJ : 0 < CJ)
    (hq : ZoneRep D G β Ω j X d ρ₀ ρ₁ CJ W J U A F)
    (hl : ∀ x, l x ∈ G.lieC) (hm : ∀ i, m i ∈ Set.Icc 0 (1 / 2048))
    (hs : TwistSize (S := D.toSeqDom) (C.toTorus X) (fun i ↦ C.toTorus (Ω i)) j
      (U.cast D.size_eq_N0) (Form0.castₗ D.size_eq_N0 l) m)
    (hp : ∀ i ≤ j, (1 + 2 ^ 9 * m i) * (d i * ρ₀ i) ≤ d' i * ρ₀ i)
    (ha : ∀ i ≤ j, d i * ρ₁ i + 2 ^ 9 * m i ≤ d' i * ρ₁ i) :
    ZoneRep D G β Ω j X d' ρ₀ ρ₁ CJ (W.gauge (zoneTransition l)) (AdF1 (zoneTransition l) J) U
      (twistedFirst (C.spacing 0) W l A) (twistedSecond (C.spacing 0) U l J F) := by
  have hz : C.toTorus (Ω 0) = Set.univ := by rw [hΩ, C.toTorus_univ]
  have ht := explicitConditions_twist (S := D.toSeqDom) hG hGc hX hN hβ hβ' hz hj
    (fun i ↦ (hd i).1) (fun i ↦ (hd i).2) h₀ (fun i ↦ (h₁ i).1) (fun i ↦ (h₁ i).2)
    hCJ hq (l := Form0.castₗ D.size_eq_N0 l) (fun x ↦ hl _) (fun i ↦ (hm i).1)
    (fun i ↦ (hm i).2) hs
  have key {u v : ℕ → ℝ} (hu : ∀ i ≤ j, u i ≤ v i) :
      LayerLe (S := D.toSeqDom) (fun i ↦ C.toTorus (Ω i)) (fun i ↦ C.toTorus (Ω i))
        j j (C.toTorus X) u v := by
    intro x _ i k hi hk
    have hmono : ∀ i < j, C.toTorus (Ω (i+1)) ⊆ C.toTorus (Ω i) :=
      fun i hi ↦ C.toTorus_mono (hanti i hi)
    obtain rfl := (inLayer_le (S := D.toSeqDom) (Ω' := fun i ↦ C.toTorus (Ω i))
        (Ω := fun i ↦ C.toTorus (Ω i)) (j := j) le_rfl hmono
        (fun _ _ ↦ subset_rfl) hi hk).antisymm
      (inLayer_le (S := D.toSeqDom) (Ω' := fun i ↦ C.toTorus (Ω i))
        (Ω := fun i ↦ C.toTorus (Ω i)) (j := j) le_rfl hmono
        (fun _ _ ↦ subset_rfl) hk hi)
    exact ⟨le_rfl, fun _ _ _ _ h ↦ h.trans (hu i hi.le)⟩
  obtain ⟨e₁,e₂,e₃,e₄⟩ := zoneCast D.size_eq_N0 (C.spacing 0) W U l A J F
  unfold ZoneRep
  rw [e₁,e₂,e₃,e₄, ← D.a0_toSeqDom]
  refine ht.restrict hβ hz subset_rfl (key ?_) (key ?_) (key ?_)
  · intro i hi
    rw [one_mul]
    exact hp i hi
  · intro i hi
    rw [one_mul]
    exact ha i hi
  · intro i hi
    rw [one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hp i hi) hCJ.le

/-- The two logarithms used for the first form stay in their charts. -/
theorem ZoneRep.zoneSmall (hΩ : Ω 0 = Finset.univ)
    (hq : ZoneRep D G β Ω j X d ρ₀ ρ₁ CJ W J U A F)
    (hd : ∀ i, d i * ρ₁ i ≤ 1 / 32) (hm : ∀ i, m i ≤ 1 / 2048)
    (hs : TwistSize (S := D.toSeqDom) (C.toTorus X) (fun i ↦ C.toTorus (Ω i)) j
      (U.cast D.size_eq_N0) (Form0.castₗ D.size_eq_N0 l) m)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn X) :
    ‖l b.2‖ + ‖Ad (W b.1 b.2) (l (b.2 + unit _ b.1))‖ < 1 / 10 ∧
    C.spacing 0 * ‖twistField (C.spacing 0) W l b.1 b.2‖ + C.spacing 0 * ‖A b.1 b.2‖ < 1 / 10 := by
  have hX := D.ef_preimage_toTorus X
  have hb' := (cast_mem_bondsOf_fineSet_iff hX).2 hb
  obtain ⟨i,hi,-⟩ := exists_inLayer (S := D.toSeqDom) (Ω := fun i ↦ C.toTorus (Ω i))
    (by rw [hΩ]; exact C.toTorus_univ) j (b.2.cast D.size_eq_N0)
  have hA := (hq.form_sup i _ hi b.1 hb').trans (hd i)
  rw [D.sp_toSeqDom, Form1.cast_apply_cast] at hA
  have hv := hq.rep b.1 _ hb'
  rw [D.aC_toSeqDom, Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast] at hv
  have hs' := hs i _ hi _ hb'.1 (by rw [dist_self, D.sp_toSeqDom]; exact (C.spacing_pos i).le)
  have hx := hs'.1.trans (hm i)
  have hD := (hs'.2.1 b.1 hb').trans (hm i)
  rw [Form0.castₗ_apply_cast] at hx
  rw [D.sp_toSeqDom, D.aC_toSeqDom, D0_castₗ_apply_cast] at hD
  obtain ⟨ht,hu⟩ := spacing_zero_mul_norm_twistField_le (S := C.toScales) (V := W)
    (A' := A) (lam := l) (b := b) hv (by norm_num : (1 : ℝ) / 2048 ≤ 1 / 128) hx hD hA
  have ha := (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le i))
    (norm_nonneg _)).trans hA
  have hq' := (div_le_one (C.spacing_pos i)).2 (C.spacing_monotone (Nat.zero_le i))
  exact ⟨by linarith only [hx,hu], by linarith only [ht,ha,hq']⟩

/-- A change of the global extension of the pair leaves its representation on `X` unchanged. -/
theorem ZoneRep.zoneCongr [NeZero N] (hj : j ≤ C.k) (hq : ZoneRep D G β Ω j X d ρ₀ ρ₁ CJ W J U A F)
    {V : Config N C.size} {J' : Form1 N C.size} (hV : ∀ μ x, V μ x ∈ G.complexified)
    (heq : EqOnBondsIn X W V) (hJ : ∀ b ∈ innerBondsIn X, J b.1 b.2 = J' b.1 b.2) :
    ZoneRep D G β Ω j X d ρ₀ ρ₁ CJ V J' U A F := by
  have hX := D.ef_preimage_toTorus X
  have hN : 4 * C.L ^ j < SequenceAverages.N0 D.toSeqDom := by
    rw [← D.size_eq_N0]
    exact C.four_mul_pow_lt_size hj
  refine ExplicitConditions.congr (S := D.toSeqDom) hq hN ?_ ?_ (fun _ _ _ ↦ rfl) hq.real_mem ?_
  · intro μ x hb
    obtain ⟨y,rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    rw [Config.cast_apply_cast, Config.cast_apply_cast]
    exact heq (μ,y) ((cast_mem_bondsOf_fineSet_iff hX).1 hb)
  · intro μ x hb
    obtain ⟨y,rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    rw [Form1.cast_apply_cast, Form1.cast_apply_cast]
    exact hJ (μ,y) ((isInteriorBond_fineSet_cast_iff hX).1 hb)
  · intro μ x
    obtain ⟨y,rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    rw [Config.cast_apply_cast]
    exact hV μ y

end CoreLean.WilsonLoop
