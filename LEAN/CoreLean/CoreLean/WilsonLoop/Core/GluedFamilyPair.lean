module

public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.GluedFamilyForms
public import CoreLean.WilsonLoop.Core.MinimalSequenceBridge

/-!
# One configuration and its current across the two regions

Core `prop:third-pair` and `prop:membership-chain`. In the intersection of the two
domains the gauge cut-off is one. On a smaller part of this intersection the two
representations have smaller bounds, leaving room to join their second forms.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators Transports LatticePaths LatticeKappa Blocks
  WalkLocal PairConcrete

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {N : ℕ} {G : GaugeGroup N}

/-- The numbers needed to pass from the given factors to the prescribed ones
by `lem:membership-twist`. -/
structure ZoneAllowance (j : ℕ) (ρ₀ ρ₁ m d d' : ℕ → ℝ) : Prop where
  factor : ∀ i, d i ∈ Set.Icc 0 1
  plaq : ∀ i ≤ j, (1 + 2 ^ 9 * m i) * (d i * ρ₀ i) ≤ d' i * ρ₀ i
  form : ∀ i ≤ j, d i * ρ₁ i + 2 ^ 9 * m i ≤ d' i * ρ₁ i

/-- Fixed domains and bounds of `prop:membership-chain`. The logarithm is known on `E`,
the outer and inner representations on `O` and `I`, and the smaller bounds on `Z`.
The cut-offs of the gauge and forms are `χ` and `θ` respectively. -/
structure ZoneSetup (D : DomainSeq C.toScales C.eM he R) (G : GaugeGroup N) where
  lie : G.LieInput
  complex : G.carrier ≤ G.complexified
  U : Config N C.size
  Ω : ℕ → Finset (Site C.size)
  j : ℕ
  h : ℕ
  X : Finset (Site C.size)
  O : Finset (Site C.size)
  I : Finset (Site C.size)
  E : Finset (Site C.size)
  Z : Finset (Site C.size)
  χ : Site C.size → ℝ
  θ : Site C.size → ℝ
  β : ℝ
  CJ : ℝ
  ρ₀ : ℕ → ℝ
  ρ₁ : ℕ → ℝ
  d : ℕ → ℝ
  dZ : ℕ → ℝ
  dO : ℕ → ℝ
  dOZ : ℕ → ℝ
  m : ℕ → ℝ
  c₀ : ℝ
  c : ℝ
  κ : ℝ
  k : ℝ
  r : ℝ
  chart : ZoneLogChart G r
  zero : Ω 0 = Finset.univ
  anti : ∀ i < j, Ω (i + 1) ⊆ Ω i
  scale : j ≤ C.k
  size : 8 < SequenceAverages.N0 D.toSeqDom
  exponent : β ∈ Set.Icc 0 1
  pos : 0 < CJ
  rad : ∀ i, 0 ≤ ρ₀ i
  small : ∀ i, ρ₁ i ∈ Set.Icc 0 (1 / 64)
  deriv : 0 ≤ c
  twist : ∀ i, m i ∈ Set.Icc 0 (1 / 2048)
  outer : ZoneAllowance j ρ₀ ρ₁ m dO d
  overlap : ZoneAllowance j ρ₀ ρ₁ m dOZ dZ
  factors : ∀ i ≤ j, 0 ≤ d i ∧ 0 ≤ dZ i
  unique : ∀ i ≤ j, dZ i * ρ₁ i ≤ 1 / 8
  margin : ∀ i ≤ j, 2 * (1 + 8 * k) * dZ i ≤ d i
  gaugeCut : IsUnitCutoff C.toScales h κ χ
  formCut : IsUnitCutoff C.toScales h k θ
  room : ZoneRoom C Ω j h O E χ c₀ c κ m
  common : ∀ x ∈ O, x ∈ I → x ∈ E ∧ χ x = 1
  left : Z ⊆ I
  right : Z ⊆ O
  nearI : ∀ x ∈ X, θ x ≠ 0 → siteNbhd {x} 2 ⊆ I
  nearO : ∀ x ∈ X, θ x ≠ 1 → siteNbhd {x} 2 ⊆ O
  cover : ∀ x ∈ X, ∀ i ≤ j, x ∈ layerOf Ω j X i →
    ((∀ z, d1 x z ≤ C.L ^ i → θ z = 1) ∧ ∀ y ∈ X, y ∈ siteNbhd {x} (C.L ^ i + 2) → y ∈ I) ∨
    ((∀ z, d1 x z ≤ C.L ^ i → θ z = 0) ∧ ∀ y ∈ X, y ∈ siteNbhd {x} (C.L ^ i + 2) → y ∈ O) ∨
    (i ≤ h ∧ siteNbhd {x} (C.L ^ i + 2) ⊆ Z)

namespace ZoneSetup

variable (P : ZoneSetup D G)

/-- The varying data of the two representations. -/
structure Values (N n : ℕ) where
  Wo : Config N n
  Wi : Config N n
  Ao : Form1 N n
  Ai : Form1 N n
  Fo : SecondEntryForms N n
  Fi : SecondEntryForms N n
  v : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (B : Values N C.size)

/-- The actual exponent of the transition. -/
def exponentForm := hmul P.χ (zoneLog P.E B.v)

/-- The configuration of `eq:third-pair`, including the bonds entering the inner region. -/
def joined : Config N C.size := fun μ x ↦
  if (μ,x) ∈ bondsIn P.I then B.Wi μ x else B.Wo.gauge (zoneTransition (P.exponentForm B)) μ x

/-- The current at the fixed lattice spacing. -/
def entry (W : Config N C.size) := current (C.spacing 0 : ℂ) P.lie W

/-- The outer representation after the transition. -/
def first := twistedFirst (C.spacing 0) B.Wo (P.exponentForm B) B.Ao

/-- The three forms of the transformed current. -/
def second := twistedSecond (C.spacing 0) P.U (P.exponentForm B) (P.entry B.Wo) B.Fo

/-- The explicit conditions with the actual current of the configuration. -/
abbrev Holds (Y : Finset (Site C.size)) (d : ℕ → ℝ) (W : Config N C.size)
    (A : Form1 N C.size) (F : SecondEntryForms N C.size) :=
  ZoneRep D G P.β P.Ω P.j Y d P.ρ₀ P.ρ₁ P.CJ W (P.entry W) P.U A F

/-- The initial representations and the bounds of `hasTwistBoundsOn_of_gauge_eq`. -/
structure Inputs : Prop where
  outer : P.Holds P.O P.dO B.Wo B.Ao B.Fo
  inner : P.Holds P.I P.d B.Wi B.Ai B.Fi
  outerZ : P.Holds P.Z P.dOZ B.Wo B.Ao B.Fo
  innerZ : P.Holds P.Z P.dZ B.Wi B.Ai B.Fi
  gauge : EqOnBondsIn P.E B.Wi (B.Wo.gauge B.v)
  close : ∀ x ∈ P.E, B.v x ∈ G.complexified ∧ ‖(B.v x : Matrix (Fin N) (Fin N) ℂ) - 1‖ < P.r
  bounds : HasTwistBoundsOn (C.spacing 0) (C.spacing P.h) P.U P.E P.E P.c₀ P.c (zoneLog P.E B.v)

variable {P B}

/-- The cut-off logarithm in the layer units. -/
theorem Inputs.twistSize (H : P.Inputs B) {Y : Finset (Site C.size)} (hY : Y ⊆ P.O) :
    TwistSize (S := D.toSeqDom) (C.toTorus Y) (fun i ↦ C.toTorus (P.Ω i)) P.j
      (P.U.cast D.size_eq_N0) (Form0.castₗ D.size_eq_N0 (P.exponentForm B)) P.m :=
  P.room.twistSize D P.gaugeCut P.deriv (fun i ↦ (P.twist i).1) H.bounds hY

/-- The exponent has values in the complex Lie algebra even off the zone. -/
theorem Inputs.exponent_mem (H : P.Inputs B) (x : Site C.size) : P.exponentForm B x ∈ G.lieC := by
  apply GaugeGroup.ofReal_smul_mem_lieC
  by_cases hx : x ∈ P.E
  · rw [zoneLog, ite_eq_left hx]
    exact (P.chart.2 _ (H.close x hx).1 (H.close x hx).2).1
  · rw [zoneLog, ite_eq_right hx]
    exact GaugeGroup.lie_subset_lieC G.zero_mem_lie

theorem Inputs.transition_mem (H : P.Inputs B) (x : Site C.size) :
    zoneTransition (P.exponentForm B) x ∈ G.complexified :=
  Subgroup.subset_closure ⟨_, H.exponent_mem x, rfl⟩

/-- On the inner bonds the configuration is literally the inner one. -/
theorem joined_inner (P : ZoneSetup D G) (B : Values N C.size) :
    EqOnBondsIn P.I (P.joined B) B.Wi := fun b hb ↦ by rw [joined, ite_eq_left hb]

/-- The expressions for the configuration coincide in the common part. -/
theorem Inputs.joined_outer (H : P.Inputs B) :
    EqOnBondsIn P.O (P.joined B) (B.Wo.gauge (zoneTransition (P.exponentForm B))) := by
  have heq (x : Site C.size) (ho : x ∈ P.O) (hi : x ∈ P.I) :
      x ∈ P.E ∧ zoneTransition (P.exponentForm B) x = B.v x := by
    obtain ⟨hx,hχ⟩ := P.common x ho hi
    refine ⟨hx, ?_⟩
    rw [zoneTransition, exponentForm, hmul, hχ, Complex.ofReal_one, one_smul,
      zoneLog, ite_eq_left hx]
    exact expU_I_smul_logM ((H.close x hx).2.trans_le P.chart.1)
  intro b hb
  by_cases hi : b ∈ bondsIn P.I
  · obtain ⟨h₀,h₁⟩ := mem_bondsIn.1 hb
    obtain ⟨k₀,k₁⟩ := mem_bondsIn.1 hi
    obtain ⟨e₀,t₀⟩ := heq _ h₀ k₀
    obtain ⟨e₁,t₁⟩ := heq _ h₁ k₁
    rw [P.joined_inner B b hi, H.gauge b (mem_bondsIn.2 ⟨e₀,e₁⟩), Config.gauge,
      Config.gauge, t₀,t₁]
  · rw [joined, ite_eq_right hi]

theorem Inputs.joined_mem (H : P.Inputs B) (μ : Fin 4) (x : Site C.size) :
    P.joined B μ x ∈ G.complexified := by
  rw [joined]
  split_ifs
  · have t := H.inner.pair_mem μ (x.cast D.size_eq_N0)
    rwa [Config.cast_apply_cast] at t
  · have t := H.outer.pair_mem μ (x.cast D.size_eq_N0)
    rw [Config.cast_apply_cast] at t
    exact mul_mem (mul_mem (H.transition_mem _) t) (inv_mem (H.transition_mem _))

/-- The configuration is unchanged where the gauge cut-off vanishes at both ends. -/
theorem Inputs.joined_outside (H : P.Inputs B) {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn P.O)
    (h₀ : P.χ b.2 = 0) (h₁ : P.χ (b.2 + unit _ b.1) = 0) :
    P.joined B b.1 b.2 = B.Wo b.1 b.2 := by
  rw [H.joined_outer b hb]
  simp [Config.gauge, zoneTransition, exponentForm, hmul, h₀, h₁]

/-- Original bounds and forms on any outer patch where the cut-off vanishes. -/
theorem Inputs.untwisted_on [NeZero N] (H : P.Inputs B) {Y : Finset (Site C.size)}
    {d : ℕ → ℝ} (hy : Y ⊆ P.O) (hχ : ∀ x ∈ Y, P.χ x = 0)
    (hq : P.Holds Y d B.Wo B.Ao B.Fo) :
    P.Holds Y d (P.joined B) B.Ao B.Fo := by
  have e : EqOnBondsIn Y (P.joined B) B.Wo := fun b hb ↦
    H.joined_outside (bondsIn_mono hy hb) (hχ _ (mem_bondsIn.1 hb).1) (hχ _ (mem_bondsIn.1 hb).2)
  exact ZoneRep.zoneCongr D P.scale hq H.joined_mem e.symm
    (fun _ hb ↦ current_congr_of_eqOnBondsIn _ P.lie e.symm hb)

private theorem zoneCubes (D : DomainSeq C.toScales C.eM he R) (Y : Finset (Site C.size)) :
    RetainedSmallField.IsCubeUnion D.toSeqDom (((2 * 0 + 1 : ℕ) : ℝ) * a0 D.toSeqDom)
      (C.toTorus Y) := by
  have h := D.isCubeUnion_toTorus_iff (e' := 0) (Nat.zero_le _) (X := Y)
  have k := h.2 (CubeGrid.isUnion_of_side_eq_one (g := C.grid 0 (Nat.zero_le _))
    (by rw [Scales.grid_side, pow_zero]) Y)
  simp only [sp, pow_zero, one_mul] at k
  simp only [mul_zero, zero_add, Nat.cast_one, one_mul]
  exact k

/-- The transformed representation with the prescribed bounds on either outer set. -/
theorem Inputs.outerHolds [NeZero N] (H : P.Inputs B) {Y : Finset (Site C.size)}
    {d d' : ℕ → ℝ} (hY : Y = P.O ∨ Y = P.Z)
    (hq : P.Holds Y d B.Wo B.Ao B.Fo) (hd : ZoneAllowance P.j P.ρ₀ P.ρ₁ P.m d d') :
    P.Holds Y d' (P.joined B) (P.first B) (P.second B) := by
  have ht := zoneCubes D Y
  have hy : Y ⊆ P.O := by rcases hY with rfl | rfl; exacts [Finset.Subset.refl _, P.right]
  have k := ZoneRep.zoneTwist D P.lie P.complex (k := 0) ht P.size P.exponent.1 P.exponent.2
    P.zero P.anti P.scale hd.factor P.rad P.small P.pos hq H.exponent_mem P.twist
    (H.twistSize hy) hd.plaq hd.form
  have e := H.joined_outer.symm.mono hy
  refine ZoneRep.zoneCongr D P.scale k H.joined_mem e ?_
  intro b hb
  have h := current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) P.lie e hb
  rw [current_gauge _ P.lie _ H.transition_mem] at h
  exact h

/-- The two representations of the same configuration, with the two bounds in the overlap. -/
theorem Inputs.pieces [NeZero N] (H : P.Inputs B) :
    P.Holds P.I P.d (P.joined B) B.Ai B.Fi ∧
    P.Holds P.O P.d (P.joined B) (P.first B) (P.second B) ∧
    P.Holds P.Z P.dZ (P.joined B) B.Ai B.Fi ∧
    P.Holds P.Z P.dZ (P.joined B) (P.first B) (P.second B) := by
  have inner {Y : Finset (Site C.size)} {d : ℕ → ℝ} (hy : Y ⊆ P.I)
      (hq : P.Holds Y d B.Wi B.Ai B.Fi) : P.Holds Y d (P.joined B) B.Ai B.Fi := by
    have e := (P.joined_inner B).symm.mono hy
    exact ZoneRep.zoneCongr D P.scale hq H.joined_mem e
      (fun _ hb ↦ current_congr_of_eqOnBondsIn _ P.lie e hb)
  exact ⟨inner (Finset.Subset.refl _) H.inner, H.outerHolds (.inl rfl) H.outer P.outer,
    inner P.left H.innerZ, H.outerHolds (.inr rfl) H.outerZ P.overlap⟩

end ZoneSetup

end CoreLean.WilsonLoop
