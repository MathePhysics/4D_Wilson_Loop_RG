module

public import CoreLean.WilsonLoop.Core.RotatedPair

/-!
# Real points along formations of the pairs of the constructions

## Main definitions

* `ConstructionClasses.RealRoots` records the correspondence at minimisers and chains.
* `ConstructionClasses.RealRoots.Conditions` states the required root estimates.
* `HasRealPoint` follows one formation of Core `def:evaluation-pairs` on both sides of
  `lem:real-point`. The right side resets each move, free field and twist as it is made.

## Main statements

* `HasRealPoint.isConstructionPair` forgets the real point.
* `IsRotationSetting.hasRealPoint` gives the real-point clause of `prop:lumped-rotations`(ii).

## Implementation notes

The formation is a relation. Two formations of the same pair can have different real points.
In particular, a free field discards the second entry, even if the parent's current is nonzero.
The classes and the root correspondence are parameters, as in `ConstructionClasses`.
-/

@[expose] public section

open Finset Complex

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Root data for Core `lem:real-point`. The membership arguments pin down the classes,
while the relations specify which evaluations belong to the same formation. In the concrete
instance the chain relation will use `Label.ChainArguments`, `Label.ChainCentre` and
`Label.IsChainParameters`, keeping the term fields and the choice of frame fixed. We do
not construct that instance here. -/
structure ConstructionClasses.RealRoots (𝓚 : ConstructionClasses C G) where
  /-- Core `def:evaluation-pairs`(i), the same regular data at `B = 0`. -/
  minimiser : ∀ {Ω j X} {q : PairOn N X} {U}, (q, U) ∈ 𝓚.minimiser Ω j X → PairOn N X → Prop
  /-- Core `def:evaluation-pairs`(ii), the same chain over the supplied parent real point,
  at the parameters one, before restriction to the reading domain. -/
  chain : ∀ {Ω n Y q₀ U₀ B Z} {q : PairOn N Z} {U}, (q, U) ∈ 𝓚.chain Ω n Y q₀ U₀ B Z →
    PairOn N Y → PairOn N Z → Prop

variable [NeZero N] {𝓚 : ConstructionClasses C G}

/-- **The distinguished pair of a step** (Core `lem:real-point`): the restriction `p` of the real
point of the pair over which the step is formed, at the fields and the functions zero.  A free field
of the kind (iv) comes with its own second entry, which is zero there. -/
def PairOn.realStep {X : Finset (Site C.size)} : ConstructionKind → PairOn N X → PairOn N X
  | .freeField, p => ⟨p.U, 0⟩
  | _, p => p

/-- Core `lem:real-point`, the real point of a specified formation. The indices through
`𝔄` are those of `IsConstructionPair`. The last pair is formed at the distinguished
parameters throughout, including in the arguments of chains.  The conditions of a stage are those of
`IsConstructionPair`. -/
inductive HasRealPoint (P : PairSpaceParams N C G) (D : ℕ → Set (Finset (Site C.size)))
    (R : EvaluationRadii) (𝓡 : 𝓚.RealRoots) :
    ℕ∞ → ConstructionKind → (ℕ → Finset (Site C.size)) → (j : ℕ) → (X : Finset (Site C.size)) →
      PairOn N X → SupportField G X → Form1 N C.size → PairOn N X → Prop
  /-- The trivial pair. -/
  | trivial {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)} (hXD : X ∈ D j)
      (hj : j ≤ C.k) :
      HasRealPoint P D R 𝓡 ⊤ .minimiser Ω j X PairOn.trivial 1 0 PairOn.trivial
  /-- The minimiser at zero. -/
  | minimiser {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)} {q : PairOn N X}
      {U : SupportField G X} (hXD : X ∈ D j) (hj : j ≤ C.k) {p : PairOn N X}
      (hr : (q, U) ∈ 𝓚.minimiser Ω j X)
      (hp : 𝓡.minimiser hr p) (h : HasExplicitConditions P Ω (R.plusBounds P.β j) j q U) :
      HasRealPoint P D R 𝓡 ⊤ .minimiser Ω j X q U 0 p
  /-- The chain at one. -/
  | chain {o₀ : ℕ∞} {κ₀ : ConstructionKind} {Ω' Ω : ℕ → Finset (Site C.size)} {n j : ℕ}
      {Y Y₁ X : Finset (Site C.size)} {q₀ : PairOn N Y} {U₀ : SupportField G Y}
      {𝔄₀ : Form1 N C.size} {q : PairOn N Y₁} {U : SupportField G Y₁}
      {p₀ : PairOn N Y} {p : PairOn N Y₁}
      (h₀ : HasRealPoint P D R 𝓡 o₀ κ₀ Ω' n Y q₀ U₀ 𝔄₀ p₀)
      (hs₀ : HasScaledConditions P Ω' R κ₀ n q₀ U₀ 𝔄₀) (ho : (n : ℕ∞) < o₀)
      (hc : (q, U) ∈ 𝓚.chain Ω' n Y q₀ U₀ 𝔄₀ Y₁) (hp : 𝓡.chain hc p₀ p) (hXY : X ⊆ Y₁)
      (h : IsFormedAt P D R Ω' Ω n j (q.restrict hXY) (SupportField.restrict X (U.extend 1))) :
      HasRealPoint P D R 𝓡 n .chain Ω j X (q.restrict hXY)
        (SupportField.restrict X (U.extend 1)) 0
        (p.restrict hXY)
  /-- The move, the free pair or the twist, with the field, the `0`-form and the second entry of the
  free pair zero. -/
  | step {o : ℕ∞} {κ' κ : ConstructionKind} {Ω' Ω : ℕ → Finset (Site C.size)} {g i j : ℕ}
      {X' X : Finset (Site C.size)} {q' : PairOn N X'} {U' : SupportField G X'}
      {𝔄' 𝔄 : Form1 N C.size} {q : PairOn N X} (A : Form1 N C.size) (ψ : Form0 N C.size)
      {p' : PairOn N X'}
      (h' : HasRealPoint P D R 𝓡 o κ' Ω' g X' q' U' 𝔄' p') (hXX' : X ⊆ X')
      (hs : (q'.restrict hXX').IsStep P R 𝓚 κ' i (SupportField.restrict X (U'.extend 1)) A ψ g κ q)
      (h : IsStage P D R κ Ω' Ω i j A 𝔄' 𝔄 q (SupportField.restrict X (U'.extend 1))) :
      HasRealPoint P D R 𝓡 o κ Ω j X q (SupportField.restrict X (U'.extend 1)) 𝔄
        ((p'.restrict hXX').realStep κ)
  /-- A fixed simultaneous transform. -/
  | gauge {o : ℕ∞} {κ : ConstructionKind} {Ω : ℕ → Finset (Site C.size)} {j : ℕ}
      {X : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G X} {𝔄 : Form1 N C.size}
      {p : PairOn N X}
      (h : HasRealPoint P D R 𝓡 o κ Ω j X q U 𝔄 p) (u : Site C.size → G.carrier) :
      HasRealPoint P D R 𝓡 o κ Ω j X (q.gauge fun x ↦ (u x : GLN)) (U.gauge u)
        (AdF1 (fun x ↦ (u x : GLN)) 𝔄)
        (p.gauge fun x ↦ (u x : GLN))

variable {P : PairSpaceParams N C G} {D : ℕ → Set (Finset (Site C.size))}
  {R : EvaluationRadii} {𝓡 : 𝓚.RealRoots} {o : ℕ∞} {κ : ConstructionKind}
  {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)}
  {q p : PairOn N X} {U : SupportField G X} {𝔄 : Form1 N C.size}

/-- Forget the distinguished evaluations in Core `lem:real-point`. -/
theorem HasRealPoint.isConstructionPair (h : HasRealPoint P D R 𝓡 o κ Ω j X q U 𝔄 p) :
    IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄 := by
  induction h with
  | trivial hd hj => exact .trivial hd hj
  | minimiser hd hj hr _ he => exact .minimiser hd hj hr he
  | chain _ hs ho hc _ hX h ih => exact .chain ih hs ho hc hX h
  | step A ψ _ hX hs h ih => exact .step A ψ ih hX hs h
  | gauge _ u ih => exact ih.gauge u

/-- The root estimates still needed for Core `lem:real-point`. A concrete instance must
supply the root currents, show that the same minimiser at zero has configuration `U` and
the layer current bound, and realise the same chain at one over each admissible real
argument, with the indicated bounds on its reading domain. The minimiser's (E1)–(E3)
then follow from the gauge field and the zero form. The layer bound on its current with
`θρ` uses the smallness of the thresholds against the radii in `prop:chain-membership`.
Identity twists are admitted wherever a twist occurs. These are hypotheses on the
classes and correspondence, including the analytic inputs of the cited results. -/
structure ConstructionClasses.RealRoots.Conditions (𝓡 : 𝓚.RealRoots)
    (P : PairSpaceParams N C G) (D : ℕ → Set (Finset (Site C.size))) (R : EvaluationRadii) :
    Prop extends 𝓚.HasRootCurrents P where
  /-- Core `def:evaluation-pairs`(i), `lem:layer-gauge-condition` at the zero datum. -/
  atZero : ∀ {Ω j X} {q : PairOn N X} {U} (hr : (q, U) ∈ 𝓚.minimiser Ω j X),
    X ∈ D j → j ≤ C.k → HasExplicitConditions P Ω (R.plusBounds P.β j) j q U →
    (∃ p, 𝓡.minimiser hr p) ∧ ∀ p, 𝓡.minimiser hr p →
      (p, U) ∈ 𝓚.minimiser Ω j X ∧ p.IsReal G ∧ (∀ b, p.U b = (U b : GLN)) ∧
        HasLayerDivergenceConditions P Ω (R.scaledBounds P.β j) j U p.J
  /-- Core `prop:chain-membership`(iii), `prop:third-pair` and `def:evaluation-pairs`(ii).
  The real argument has already been constructed by induction. -/
  atOne : ∀ {o κ Ω' Ω n j Y Z X q₀ U₀ B p₀} {q : PairOn N Z} {U}
    (_h : HasRealPoint P D R 𝓡 o κ Ω' n Y q₀ U₀ B p₀),
    HasScaledConditions P Ω' R κ n q₀ U₀ B → (n : ℕ∞) < o →
    IsConstructionPair P D R 𝓚 o κ Ω' n Y p₀ U₀ 0 → HasScaledConditions P Ω' R κ n p₀ U₀ 0 →
    p₀.IsReal G → j ≤ n → (∀ l ≤ j, Ω l ⊆ Ω' l) →
    ∀ (hc : (q, U) ∈ 𝓚.chain Ω' n Y q₀ U₀ B Z) (hX : X ⊆ Z), X ∈ D j →
    HasExplicitConditions P Ω (R.plusBounds P.β j) j (q.restrict hX)
      (SupportField.restrict X (U.extend 1)) →
    (∃ p, 𝓡.chain hc p₀ p) ∧ ∀ p, 𝓡.chain hc p₀ p →
      (p, U) ∈ 𝓚.chain Ω' n Y p₀ U₀ 0 Z ∧ p.IsReal G ∧
      HasExplicitConditions P Ω (if j < n then R.scaledBounds P.β j else R.plusBounds P.β j)
        j (p.restrict hX) (SupportField.restrict X (U.extend 1))
  /-- Core `def:evaluation-pairs`(v), zero satisfies the twist bounds. -/
  zero_twist : ∀ {i X U l}, l ∈ 𝓚.twist i X U → 0 ∈ 𝓚.twist i X U

/-- Core `def:evaluation-pairs`(iv) at zero field and zero second entry. -/
theorem PairOn.isFreeFieldPair_zero (q : PairOn N X) (P : PairSpaceParams N C G)
    (R : EvaluationRadii) (i : ℕ) (U : SupportField G X) :
    q.IsFreeFieldPair C G P.βd (R.ρ₂ i) (R.ρ₀ i / R.CJ) i U ⟨q.U, 0⟩ 0 where
  U_eq b := by
    have e : expU ((I * C.spacing 0) • (0 : Form1 N C.size) b.1.1 b.1.2) = 1 := by
      ext1
      simp
    rw [e, one_mul]
  A_mem _ _ := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  field_size := .zero (R.ρ₂_pos _).le
  J_mem _ := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  size := ⟨0, SecondEntryForms.isFormOf_zero _ _ _ _, .zero _ _ _ _ _
    (div_nonneg (R.ρ₀_pos _).le (zero_le_one.trans R.one_le_CJ))⟩

section Examples

-- Both classes of roots contain the trivial pair and every twist class contains zero.
private def singletons (C : CubeSystem) (G : GaugeGroup N) : ConstructionClasses C G where
  minimiser _ _ _ := {(PairOn.trivial, 1)}
  chain _ _ _ _ _ _ _ := {(PairOn.trivial, 1)}
  twist _ _ _ := {0}

private def identityRoots (C : CubeSystem) (G : GaugeGroup N) :
    (singletons C G).RealRoots where
  minimiser _ p := p = PairOn.trivial
  chain _ _ p := p = PairOn.trivial

private theorem singleton_current (h : (q, U) = (PairOn.trivial, 1)) :
    q.EqOnInterior (q.basePair (C.spacing 0) P.setting.hG 0) := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  simpa using PairOn.eqOnInterior_basePair_ofCurrent (Z := X) (C.spacing 0) P.setting.hG 1

example : (identityRoots C G).Conditions P D R where
  minimiser h := singleton_current (P := P) h
  chain h := singleton_current (P := P) h
  atZero := by
    intro Ω j X q U hr _ _ _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (q, U) = (PairOn.trivial, 1) from hr)
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro p (rfl : p = PairOn.trivial)
    exact ⟨hr, PairOn.trivial_isReal, fun _ ↦ rfl, 0, SecondEntryForms.isFormOf_zero _ _ _ _,
      fun m hm ↦ .zero _ _ _ _ _ (R.nonnegUpTo_scaledBounds P.β_lt_one.le m hm).2.1⟩
  atOne := by
    intro o κ Ω' Ω n j Y Z X q₀ U₀ B p₀ q U _ _ _ _ _ _ _ _ hc hX _ _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (q, U) = (PairOn.trivial, 1) from hc)
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro p (rfl : p = PairOn.trivial)
    refine ⟨hc, PairOn.trivial_isReal, 0, 0, ?_⟩
    rw [SupportField.extend_one_one]
    split
    · exact isLayerPairRep_trivial_scaledBounds P.β_lt_one.le P.Br_nonneg
    · exact isLayerPairRep_trivial_plusBounds P.β_pos.le P.β_lt_one.le P.Br_nonneg
  zero_twist _ := Set.mem_singleton _

example (hd : X ∈ D j) (hj : j ≤ C.k) :
    HasRealPoint P D R 𝓡 ⊤ .freeField Ω j X PairOn.trivial 1 0 PairOn.trivial := by
  have ht : HasRealPoint P D R 𝓡 ⊤ .minimiser Ω j X PairOn.trivial 1 0 PairOn.trivial :=
    .trivial hd hj
  have he := ht.isConstructionPair.hasExplicitConditions
  have hb : HasBaseCurrentConditions (X := X) P Ω (R.plusBounds P.β j) j PairOn.trivial 1 0 := by
    rw [HasBaseCurrentConditions, PairOn.basePair, PairOn.base_zero]
    simpa using he.hasLayerDivergenceConditions
  have e := SupportField.restrict_extend 1 (1 : SupportField G X)
  have h := HasRealPoint.step (j := j) (X := X) (Ω := Ω) (𝔄 := 0) 0 0 ht Subset.rfl
    (.freeField (.inl rfl) (PairOn.trivial.isFreeFieldPair_zero P R j _))
    { le := le_rfl
      label := fun _ _ ↦ Subset.rfl
      dom := hd
      explicit := e.symm ▸ he
      field := isLogMoveField_zero _ _
      base := fun _ ↦ e.symm ▸ hb }
  rwa [e] at h

end Examples

/-- Core `prop:lumped-rotations`(ii). In the twisted formation supplied by
`IsRotationSetting.isConstructionPair`, resetting the twist preserves the parent's
specified real point. -/
theorem IsRotationSetting.hasRealPoint {hj : j ≤ C.k} {A' 𝔄' : Form1 N C.size}
    {F : SecondEntryForms N C.size} {𝒜 : Finset (Site C.size)}
    {v : Site C.size → Site C.size → G.carrier} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {r ν : ℝ} (h : IsRotationSetting P R Ω j hj q U A' F 𝒜 v g r ν)
    (hL : 7 ≤ C.L ^ j) (hρ₁ : ∀ i ≤ j, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ j ≤ 1)
    (hp : HasRealPoint P D R 𝓡 o κ Ω j X q U 𝔄 p) (hs : HasScaledConditions P Ω R κ j q U 𝔄)
    (hc : 𝓚.HasRootCurrents P) (hR : R.IsValidForBaseCurrent P.β C.L C.k)
    (hk : κ ≠ .twisted) (hl : C.rotationTwist j 𝒜 v g ∈ 𝓚.twist j X U)
    (ha : IsLogMoveField (C.spacing 0) X
      (twistField (C.spacing 0) q.toConfig (C.rotationTwist j 𝒜 v g)) 𝔄 𝔄') :
    HasRealPoint P D R 𝓡 o .twisted Ω j X
        (q.gauge fun x ↦ expU (I • C.rotationTwist j 𝒜 v g x)) U 𝔄' p ∧
      HasScaledConditions P Ω R .twisted j
        (q.gauge fun x ↦ expU (I • C.rotationTwist j 𝒜 v g x)) U 𝔄' := by
  have hq := hp.isConstructionPair
  obtain ⟨ht, hs'⟩ := h.isConstructionPair hL hρ₁ hρ₂ hq hs hc hR hk hl ha
  refine ⟨?_, hs'⟩
  obtain ⟨hU, hA, hsize⟩ := h.twistField_spec hL hρ₁ hρ₂
  have e := SupportField.restrict_extend 1 U
  have key := HasRealPoint.step (X := X) (j := j) (Ω := Ω) (𝔄 := 𝔄')
    (twistField (C.spacing 0) q.toConfig (C.rotationTwist j 𝒜 v g)) (C.rotationTwist j 𝒜 v g)
    hp Subset.rfl
    (.twisted hk (e.symm ▸ hl) hU hA (e.symm ▸ hsize.mono_const h.mul_le_ρ₂))
    { le := le_rfl
      label := fun _ _ ↦ Subset.rfl
      dom := hq.mem_domains
      explicit := e.symm ▸ ht.hasExplicitConditions
      field := ha
      base := fun _ ↦ e.symm ▸ ht.hasBaseCurrentConditions hc hR }
  rwa [e] at key

/-- Core `prop:lumped-rotations`(ii) at the canonical field of the move. The prescribed
real point is unchanged when the twist is reset (Core `lem:real-point`). -/
theorem IsRotationSetting.hasRealPoint_of_isValidForFactorField
    {hj : j ≤ C.k} {A' : Form1 N C.size}
    {F : SecondEntryForms N C.size} {𝒜 : Finset (Site C.size)}
    {v : Site C.size → Site C.size → G.carrier} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {r ν : ℝ} (h : IsRotationSetting P R Ω j hj q U A' F 𝒜 v g r ν)
    (hL : 7 ≤ C.L ^ j) (hρ₁ : ∀ i ≤ j, R.ρ₁ i ≤ 1 / 64)
    (hp : HasRealPoint P D R 𝓡 o κ Ω j X q U 𝔄 p) (hs : HasScaledConditions P Ω R κ j q U 𝔄)
    (hc : 𝓚.HasRootCurrents P) (hR : R.IsValidForBaseCurrent P.β C.L C.k)
    {β₀ c : ℝ} (hF : R.IsValidForFactorField β₀ c C.k)
    (hk : κ ≠ .twisted) (hl : C.rotationTwist j 𝒜 v g ∈ 𝓚.twist j X U) :
    HasRealPoint P D R 𝓡 o .twisted Ω j X
        (q.gauge fun x ↦ expU (I • C.rotationTwist j 𝒜 v g x)) U
        (movedFormOn (C.spacing 0) X
          (twistField (C.spacing 0) q.toConfig (C.rotationTwist j 𝒜 v g)) 𝔄) p ∧
      HasScaledConditions P Ω R .twisted j
        (q.gauge fun x ↦ expU (I • C.rotationTwist j 𝒜 v g x)) U
        (movedFormOn (C.spacing 0) X
          (twistField (C.spacing 0) q.toConfig (C.rotationTwist j 𝒜 v g)) 𝔄) := by
  have hρ₂ := (hF.ρ₂_le hj).trans (by norm_num : (1 : ℝ) / 1024 ≤ 1)
  exact h.hasRealPoint hL hρ₁ hρ₂ hp hs hc hR hk hl
    (h.isLogMoveField_movedFormOn hL hρ₁ hρ₂
      (hp.isConstructionPair.spacing_zero_mul_norm_moveField_le hF))

end CoreLean.WilsonLoop
