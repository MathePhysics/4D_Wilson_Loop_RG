module

public import CoreLean.WilsonLoop.Core.OpenMove
public import CoreLean.WilsonLoop.Core.OpenBoundary
public import CoreLean.WilsonLoop.Core.OldTermFunctions
public import CoreLean.WilsonLoop.Core.StepSystems

@[expose] public section

/-!
# The old boundary terms at the representative of a pair, and near it

A step evaluates the boundary and relic terms of the earlier scales along moves over a representative of its argument. That the moved arguments lie in the domain of a term
is known over the fields of a joined pair. The representative has other fields: it is a transform by `G`, and it is trivial off the support of the label.

* `MoveBase.isRead_of_rel`: what the function of a term uses passes from data to related data, by the invariance of the domain under `G` and its locality.
* `eventually_adBound`: the bound of a rotation holds near it with any larger constant.
* `OldTerm.eventually_isRead`: what the function of a term uses holds at all arguments near a representative, for forms with slightly smaller numbers. The bounds of the
  rotation are not strict, but a move leaves room for a rotation with the margin `9/8` in the place of `1`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair

local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {j n : ℕ} {h₀ : ℕ} {c C α : ℝ}

/-- **The bound of a rotation holds near it with a larger constant.** -/
theorem eventually_adBound {E : Type*} [TopologicalSpace E] {r : E → (Matrix (Fin N) (Fin N) ℂ)ˣ} {z₀ : E} (h1 : ContinuousAt (fun z => (r z : Matrix (Fin N) (Fin N) ℂ)) z₀)
    (h2 : ContinuousAt (fun z => (((r z)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) z₀) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (h : AdBound (r z₀) a) :
    ∀ᶠ z in 𝓝 z₀, AdBound (r z) b := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 ((b - a) / (3 * (a + 1))) := ⟨_, rfl⟩
  have hba := sub_pos.2 hab
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδ2 : 3 * δ * (a + 1) ≤ b - a := by
    have h3 := (le_div_iff₀ (by positivity : 0 < 3 * (a + 1))).1 (hδ ▸ min_le_right 1 ((b - a) / (3 * (a + 1))))
    linarith only [h3]
  have k1 : ∀ᶠ z in 𝓝 z₀, ‖((r z * (r z₀)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < δ := by
    have h3 : ContinuousAt (fun z => ‖(r z : Matrix (Fin N) (Fin N) ℂ) * (((r z₀)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖) z₀ :=
      ((h1.mul continuousAt_const).sub continuousAt_const).norm
    exact h3.eventually_lt continuousAt_const (by rw [Units.mul_inv, sub_self, norm_zero]; exact hδ0)
  have k2 : ∀ᶠ z in 𝓝 z₀, ‖(((r z * (r z₀)⁻¹)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < δ := by
    have h3 : ContinuousAt (fun z => ‖(r z₀ : Matrix (Fin N) (Fin N) ℂ) * (((r z)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖) z₀ :=
      ((continuousAt_const.mul h2).sub continuousAt_const).norm
    refine (h3.eventually_lt continuousAt_const (by rw [Units.mul_inv, sub_self, norm_zero]; exact hδ0)).mono fun z hz => ?_
    rw [_root_.mul_inv_rev, _root_.inv_inv, Units.val_mul]
    exact hz
  filter_upwards [k1, k2] with z k3 k4
  have k5 : AdBound (r z * (r z₀)⁻¹) (1 + 3 * δ) := AnchorBound.adBound ⟨k3.le, k4.le⟩ (by
    have := mul_le_mul_of_nonneg_left hδ1 hδ0.le
    linarith only [this, pow_two δ])
  have k6 := k5.mul (by positivity) ha h
  rw [inv_mul_cancel_right] at k6
  exact k6.mono (by linarith only [hδ2, hδ0])

section Transfer

variable {P : Type*} {π : CubeGrid (SequenceAverages.N0 (oldSeq S n))} {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)}
  {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))} {Ω : ℕ → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {rb : BoundaryRadii} {geo : BoundaryGeometry π}
  {Sd : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n)))}
  {adm : Finset π.Idx → Set (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} {X : Finset π.Idx}
  {W : Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n)))}

/-- The two blocks of a bond keep their properties under a gauge transformation with values in `G`, at a gauge field which agrees with the transform on the blocks. -/
theorem MoveBlocks.gauge {𝔅 : Set (BPt (oldSeq S n))} {U U' : Config N (SequenceAverages.N0 (oldSeq S n))} {u : Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.carrier) (hU : ∀ μ x, x ∈ blockSet (oldSeq S n) 𝔅 → x + unit _ μ ∈ blockSet (oldSeq S n) 𝔅 → U' μ x = U.gauge u μ x) {i : ℕ}
    {p₁ p₂ : BPt (oldSeq S n)} {μ : Fin 4} {y : Level[oldSeq S n, i]} (h : MoveBlocks (oldSeq S n) U α 𝔅 i p₁ p₂ μ y) : MoveBlocks (oldSeq S n) U' α 𝔅 i p₁ p₂ μ y := by
  refine ⟨h.toBondBlocks, h.mem₁, h.mem₂, fun ρ ν x h0 h1 h2 h3 => ?_⟩
  have e : CoreLean.plaq U' ρ ν x = CoreLean.plaq (U.gauge u) ρ ν x :=
    plaq_congr_in (F := blockSet (oldSeq S n) 𝔅) (fun μ x hx => hU μ x hx.1 hx.2) ⟨h.subset h0, h.subset h1, h.subset h2, h.subset h3⟩
  have e' : (((CoreLean.plaq (U.gauge u) ρ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) =
      Ad (u x) (((CoreLean.plaq U ρ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
    rw [plaq_gauge]
    simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [e, e', GaugeGroup.hs_Ad (hu x)]
  exact h.plaq ρ ν x h0 h1 h2 h3

/-- **What the function of a term uses passes to related data** `e'`: those of a transform by `u` with values in `G`, which agree with the transform where the term reads
them. The moved arguments of `e` lie in the domain (`hdom`); the domain is invariant under `u`, if the new rotation is admissible (`had`), and local. -/
theorem MoveBase.isRead_of_rel (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hle : G.carrier ≤ G.complexified) (hnk : n ≤ S.k)
    (hbig : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S) (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω rb geo Sd adm) (hX : X ∈ 𝒟) (hint : B.InteriorLocal X)
    {F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))} {p : P} {𝔅 : Set (BPt (oldSeq S n))} {Ao : Finset (Site (SequenceAverages.N0 (oldSeq S n)))}
    {Z Zs : Set (Tor (ellT S.L S.mT))} {V V' : Config N (SequenceAverages.N0 S)} {β ts ε : ℝ} {e e' : MoveBase N (SequenceAverages.N0 (oldSeq S n)) j}
    {u : Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier)
    (hV : ∀ μ x, (μ, x) ∈ bondsSet S Z ∪ bondsSet S Zs → V' μ x = V.gauge u μ x) (hY : ∀ x ∈ B.support X, x ∈ blockSet (oldSeq S n) 𝔅)
    (hfield : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sd (B.support X) (i + 1) →
      (∃ p₁ p₂ : BPt (oldSeq S n), MoveBlocks (oldSeq S n) e.U α 𝔅 i p₁ p₂ μ (crd (oldSeq S n) i ((oldSeq S n).ef x))) ∧ e.h i μ x ∈ G.lieC ∧ ‖e.h i μ x‖ ≤ 1 / 16)
    (hbonds : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sd (B.support X) (i + 1) →
      SFCov.ups (hS (oldSeq S n)) (oldSeq S n).mT (oldSeq S n).k i (crd (oldSeq S n) i ((oldSeq S n).ef x)) = x)
    (hdom : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ t < ts, FieldBounds S Z n V β t H → FieldBounds S Zs n V β (t * ε) H →
      SmallMove G (oldSeq S n) c e.U e.A (cutForm W H) α 𝔅 ∧ e.triple (S := oldSeq S n) hG W (B.support X) (geo.boundaryBondsIn Sd (B.support X)) H ∈ B.domain X F p)
    (hR : MoveRel (oldSeq S n) u 1 𝔅 (B.support X) (geo.boundaryBondsIn Sd (B.support X)) e e')
    (hU : ∀ μ x, x ∈ blockSet (oldSeq S n) 𝔅 → x + unit _ μ ∈ blockSet (oldSeq S n) 𝔅 → e'.U μ x = e.U.gauge u μ x)
    (hs' : SmallMove G (oldSeq S n) c e'.U e'.A 0 α 𝔅) (hD' : ∀ ν x, e'.D ν x ∈ G.lieC) (hr' : ∀ x, e'.r x ∈ G.complexified)
    (had : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ t < ts, FieldBounds S Z n V' β t H → FieldBounds S Zs n V' β (t * ε) H →
      SmallMove G (oldSeq S n) c e'.U e'.A (cutForm W H) α 𝔅 → ∀ r' : Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
        (∀ y ∈ Ao, r' y = (e'.triple (S := oldSeq S n) hG W (B.support X) (geo.boundaryBondsIn Sd (B.support X)) H).2.1 y) → r' ∈ adm X) (hAo : Ao ⊆ B.support X) :
    e'.IsRead hG c α 𝔅 B geo Sd X F p W Ao (adm X) Z Zs V' β ts ε := by
  refine ⟨hY, hD', hr', fun i μ x hx => ?_, hbonds, fun H' hH' t ht f1 f2 => ?_⟩
  · obtain ⟨⟨p₁, p₂, k1⟩, k2, k3⟩ := hfield i μ x hx
    rw [hR.field i μ x hx, SmallPlaquettes.norm_Ad_unitary G (hu x)]
    exact ⟨⟨p₁, p₂, k1.gauge hu hU⟩, GaugeGroup.Ad_mem_lieC hG (hle (hu x)) k2, k3⟩
  -- the form over the first data
  obtain ⟨v, hv⟩ : ∃ v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, v = fun x => (u x)⁻¹ := ⟨_, rfl⟩
  have hvG : ∀ x, v x ∈ G.carrier := fun x => by rw [hv]; exact G.carrier.inv_mem (hu x)
  obtain ⟨H, hH⟩ : ∃ H : Form1 N (SequenceAverages.N0 S), H = AdF1 v H' := ⟨_, rfl⟩
  have e1 : AdF1 u H = H' := by
    rw [hH, hv]
    funext μ x
    change Ad (u x) (Ad (u x)⁻¹ (H' μ x)) = H' μ x
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  have hHm : ∀ ν x, H ν x ∈ G.lieC := fun ν x => by rw [hH]; exact GaugeGroup.Ad_mem_lieC hG (hle (hvG x)) (hH' ν x)
  have hV' : ∀ μ x, (μ, x) ∈ bondsSet S Z ∪ bondsSet S Zs → V μ x = V'.gauge v μ x := fun μ x hx => by
    change V μ x = v x * V' μ x * (v (x + unit _ μ))⁻¹
    rw [hV μ x hx, hv]
    change V μ x = (u x)⁻¹ * (u x * V μ x * (u (x + unit _ μ))⁻¹) * ((u (x + unit _ μ))⁻¹)⁻¹
    group
  have g1 : FieldBounds S Z n V β t H := by rw [hH]; exact f1.gauge hnk hbig hvG fun μ y hy => hV' μ y (Or.inl hy)
  have g2 : FieldBounds S Zs n V β (t * ε) H := by rw [hH]; exact f2.gauge hnk hbig hvG fun μ y hy => hV' μ y (Or.inr hy)
  obtain ⟨d1, d2⟩ := hdom H hHm t ht g1 g2
  have d1' : SmallMove G (oldSeq S n) c e.U e.A (moveForm hG (oldSeq S n) W H) α 𝔅 := by rw [moveForm_of_mem (S := oldSeq S n) hHm]; exact d1
  have d3 : SmallMove G (oldSeq S n) c e'.U e'.A (cutForm W H') α 𝔅 := by
    refine ⟨hs'.nonneg, hs'.le, hs'.gauge, hs'.chart, fun μ x => ⟨(hs'.mem μ x).1, cutForm_mem hG hH' μ x⟩, fun μ x h1 h2 => ⟨(hs'.size μ x h1 h2).1, ?_⟩⟩
    have h3 := (d1.size μ x h1 h2).2
    have h4 : ‖cutForm W H' μ x‖ = ‖cutForm W H μ x‖ := by
      rw [← e1]
      unfold cutForm
      split_ifs
      exacts [SmallPlaquettes.norm_Ad_unitary G (hu x) _, rfl]
    rw [h4]; exact h3
  refine ⟨d3, ?_, had H' hH' t ht f1 f2 d3⟩
  -- the moved arguments are related
  obtain ⟨T, hT⟩ : ∃ T : BdArgs N (SequenceAverages.N0 (oldSeq S n)) j (B.support X), T = e.triple (S := oldSeq S n) hG W (B.support X) (geo.boundaryBondsIn Sd (B.support X)) H := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T' : BdArgs N (SequenceAverages.N0 (oldSeq S n)) j (B.support X), T' = e'.triple (S := oldSeq S n) hG W (B.support X) (geo.boundaryBondsIn Sd (B.support X)) H' := ⟨_, rfl⟩
  have r1 : ∀ b, T'.1.U b = (T.1.gauge u).U b := fun b => by rw [hT, hT', ← e1]; exact hR.triple_U hu hHm hY b
  have r2 : ∀ b : bondsIn (B.support X), IsInteriorBond (oldSeq S n) (B.support X : Set (Site (SequenceAverages.N0 (oldSeq S n)))) b.1.1 b.1.2 → T'.1.J b = (T.1.gauge u).J b :=
    fun b hb => by rw [hT, hT', ← e1]; exact hR.triple_J hu hHm hY b hb
  have r3 : ∀ x ∈ B.support X, T'.2.1 x = (u * T.2.1) x := fun x hx => by
    rw [hT, hT', ← e1]
    exact (hR.triple_rotation K hSq hu hHm hY d1' hx).trans (mul_one _)
  have r4 : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sd (B.support X) (i + 1) → T'.2.2 i μ x = adForms u T.2.2 i μ x := fun i μ x hx => by
    obtain ⟨⟨p₁, p₂, hb⟩, -⟩ := hfield i μ x hx
    rw [hT, hT', ← e1]
    exact hR.triple_field K hSq hu hHm d1' hx (hbonds i μ x hx) hb
  rw [← hT] at d2
  have m1 : u * T.2.1 ∈ adm X := had H' hH' t ht f1 f2 d3 _ fun y hy => by rw [← hT']; exact (r3 y (hAo hy)).symm
  have m2 := hB.gauge_mem X hX F p T d2 u hu m1
  have m3 := (hB.rotation_local X hX F p (T.1.gauge u) (adForms u T.2.2) T'.2.1 (u * T.2.1) r3).1.2 m2
  have m4 := (hB.boundary_local X hX F p (T.1.gauge u) T'.2.1 T'.2.2 (adForms u T.2.2) r4).1.2 m3
  have m5 := (hint F p T'.1 (T.1.gauge u) T'.2.1 T'.2.2 (funext r1) r2).1.2 m4
  rw [← hT']
  exact m5

end Transfer

namespace OldTerm

variable {P : Type*} {o : OldTerm N S n P} {hj : o.j ≤ j} {fl : ScaleForms N (SequenceAverages.N0 S)} {p : P} {Xd Zs : Set (Tor (ellT S.L S.mT))} {β ts E : ℝ}

/-- **What the function of an old term uses holds at all arguments near a representative**, for the forms with numbers less than `t' < t_*`. The domain of the term is open
relative to the admissible rotations and boundary fields (`hO`); the rotation and the boundary field of the representative are those of a term at scale `n + 1` (`hrot`,
`hfield`), and the numbers of the step satisfy the conditions of `prop:boundary-potentials`(i); near the representative the rotations of the moved arguments are admissible at
the anchors (`had`). -/
theorem eventually_isRead (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hle : G.carrier ≤ G.complexified) (hbig : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    {x : RepArgs N (SequenceAverages.N0 S) j} (hb : x.IsBase G) (hl : x.LieForms G) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC) (h : o.IsRead hG hj c α fl p Xd Zs β ts E x)
    (hAs : ∀ μ y, y ∈ blockSet (oldSeq S n) o.𝔅 → y + unit _ μ ∈ blockSet (oldSeq S n) o.𝔅 → vectorBlockSpacing (oldSeq S n) y * ‖x.A μ y‖ < c)
    (hts : ts ≤ c) (hE : 0 ≤ E) (hE1 : E ≤ 1) (hjn : o.j ≤ n) {rb : BoundaryRadii} (hρ : rb.IsValid o.j) (hd : ∀ i, rb.field i ≤ 1 / 16) (hθ : ∀ i, 1 ≤ i → i ≤ n + 1 → 0 < rb.rotation i)
    {Ωb : ℕ → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} (hΩ : ∀ i ≤ n + 1, ∀ y, y ∈ Ωb i ↔ S.ef y ∈ S.Ω i)
    (hblocks : ∀ (i : Fin o.j) μ y, (μ, y) ∈ o.geo.boundaryBondsIn o.Sd (o.B.support o.X) (i + 1) → ∃ p₁ p₂ : BPt (oldSeq S n),
      MoveBlocks (oldSeq S n) x.U α o.𝔅 i p₁ p₂ μ (crd (oldSeq S n) i ((oldSeq S n).ef y)) ∧ ∀ ν z, (ν, z) ∈ bondsSet S Xd →
        z ∈ twoBlocks (oldSeq S n) p₁ p₂ → z + unit _ ν ∈ twoBlocks (oldSeq S n) p₁ p₂ → z ∈ fineSet S Zs ∧ z + unit _ ν ∈ fineSet S Zs)
    (hrot_le : ∀ i, 1 ≤ i → i ≤ o.j → 16 * (C * (ts / (S.L : ℝ) ^ (n - i))) ≤ rb.rotation i * 2⁻¹ ^ (n - i))
    (hfield_le : ∀ i, i + 1 ≤ o.j → 8 * (C * (ts * E / (S.L : ℝ) ^ (n - (i + 1)))) ≤ 3 * (rb.field (i + 1) * 2⁻¹ ^ (n + 1 - (i + 1))))
    (hrot : IsRotation (n := SequenceAverages.N0 (oldSeq S n)) G Ωb ⟨rb.rotation, 1, rb.field⟩ (n + 1) (o.B.support o.X) x.r)
    (hfield : ∀ (i : Fin o.j) μ y, (μ, y) ∈ o.geo.boundaryBondsIn o.Sd (o.B.support o.X) (i + 1) →
      ‖x.h (Fin.castLE hj i) μ y‖ < rb.field (i + 1) * (1 + 1 * 2⁻¹ ^ (n + 1 - (i + 1))) / 2)
    (hO : BdArgs.IsRelOpen (Y := o.B.support o.X) G {t | t.2.1 ∈ o.ad ∧ IsRotation G Ωb rb o.j (o.B.support o.X) t.2.1 ∧
      IsBoundaryField G rb o.j (o.geo.boundaryBondsIn o.Sd (o.B.support o.X)) t.2.2} (o.B.domain o.X fl p))
    (had : ∀ᶠ z in 𝓝 (x.coords hG), ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν y, H ν y ∈ G.lieC) → ∀ t < ts, FieldBounds S Xd n x.U β t H → FieldBounds S Zs n x.U β (t * E) H →
      SmallMove G (oldSeq S n) c x.U (x.ofCoords z).A (cutForm (bondsSet S Xd) H) α o.𝔅 → ∀ r' : Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
        (∀ y ∈ o.An, r' y = (((x.ofCoords z).moveBase hG hj).triple (S := oldSeq S n) hG (bondsSet S Xd) (o.B.support o.X)
          (o.geo.boundaryBondsIn o.Sd (o.B.support o.X)) H).2.1 y) → r' ∈ o.ad)
    {ts' : ℝ} (hts' : ts' < ts) : ∀ᶠ z in 𝓝 (x.coords hG), o.IsRead hG hj c α fl p Xd Zs β ts' E (x.ofCoords z) := by
  have e0 : x.ofCoords (x.coords hG) = x := RepArgs.ofCoords_coords hl.1 hl.2 hh
  have hbz := fun z => RepArgs.IsBase.ofCoords (T := S) (hG := hG) hb z
  have hlz := fun z => RepArgs.lieForms_ofCoords (T := S) (hG := hG) (x₀ := x) z
  have hhz : ∀ (z : RepCoords hG (SequenceAverages.N0 S) j) i μ y, (x.ofCoords z).h i μ y ∈ G.lieC := fun z i μ y => (z.2.2.2 i μ y).2
  -- the bounds of the rotation near the representative, with the margin `9/8`
  have h1 : ∀ᶠ z in 𝓝 (x.coords hG), IsRotation (n := SequenceAverages.N0 (oldSeq S n)) G Ωb ⟨rb.rotation, 9 / 8, rb.field⟩ (n + 1) (o.B.support o.X) (x.ofCoords z).r := by
    have h2 : ∀ᶠ z in 𝓝 (x.coords hG), ∀ y : Site (SequenceAverages.N0 S), ∀ i : Fin (n + 2), y ∈ o.B.support o.X → 1 ≤ (i : ℕ) → (y ∈ Ωb i ∨ (i : ℕ) = 1) → y ∉ Ωb (i + 1) →
        AdBound ((x.ofCoords z).r y) (1 + 9 / 8 * rb.rotation i * 2⁻¹ ^ (n + 1 - (i : ℕ))) := by
      refine Filter.eventually_all.2 fun y => Filter.eventually_all.2 fun i => Filter.eventually_imp_distrib_left.2 fun k1 => Filter.eventually_imp_distrib_left.2 fun k2 =>
        Filter.eventually_imp_distrib_left.2 fun k3 => Filter.eventually_imp_distrib_left.2 fun k4 => ?_
      have k5 := RepArgs.analyticAt_r (x₀ := x) (x.coords hG) y
      have k6 := hθ i k2 (by omega)
      have k7 : 0 < rb.rotation i * 2⁻¹ ^ (n + 1 - (i : ℕ)) := by positivity
      refine eventually_adBound (r := fun z => (x.ofCoords z).r y) (a := 1 + 1 * rb.rotation i * 2⁻¹ ^ (n + 1 - (i : ℕ))) k5.1.continuousAt k5.2.continuousAt
        (by linarith only [k7]) (by linarith only [k7]) ?_
      rw [e0]
      exact (hrot y k1).2 i k2 (by omega) k3 k4
    exact h2.mono fun z hz y hy => ⟨(hbz z).r_mem y, fun i k1 k2 k3 k4 => hz y ⟨i, by omega⟩ hy k1 k3 k4⟩
  have h2 : ∀ᶠ z in 𝓝 (x.coords hG), ∀ (i : Fin o.j) μ y, (μ, y) ∈ o.geo.boundaryBondsIn o.Sd (o.B.support o.X) (i + 1) →
      ‖(x.ofCoords z).h (Fin.castLE hj i) μ y‖ < rb.field (i + 1) * (1 + 1 * 2⁻¹ ^ (n + 1 - (i + 1))) / 2 := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun y => Filter.eventually_imp_distrib_left.2 fun k1 => ?_
    have k3 : ContinuousAt (fun z => ‖(x.ofCoords z).h (Fin.castLE hj i) μ y‖) (x.coords hG) :=
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (RepArgs.analyticAt_moveBase_h (hG := hG) hj (x₀ := x) (x.coords hG) i) μ) y).continuousAt.norm
    exact k3.eventually_lt continuousAt_const (by rw [e0]; exact hfield i μ y k1)
  refine MoveBase.eventually_isRead (S := S) (U₀ := x.U) (A := fun z => (x.ofCoords z).A) (D := fun z => ((x.ofCoords z).moveBase hG hj).D) (r := fun z => (x.ofCoords z).r)
    (h := fun z => ((x.ofCoords z).moveBase hG hj).h) K hSq hG hle hbig hE (W := bondsSet S Xd) subset_rfl (RepArgs.analyticAt_moveBase_A _) (RepArgs.analyticAt_moveBase_D hj _)
    (fun y => (RepArgs.analyticAt_r _ y).1) (fun i => RepArgs.analyticAt_moveBase_h hj _ i) (ts := ts) ?_ ?_ ?_
    (Eventually.of_forall fun z => ⟨(hlz z).1, RepArgs.moveBase_D_mem hj hle (hbz z) (hlz z), (hbz z).r_mem, fun i μ y => hhz z _ μ y⟩) hO ?_ hts'
  · have k := h
    rw [← e0] at k
    exact k
  · intro μ y k1 k2
    change vectorBlockSpacing (oldSeq S n) y * ‖(x.ofCoords (x.coords hG)).A μ y‖ < c
    rw [e0]
    exact hAs μ y k1 k2
  · intro i μ y k1
    change ‖(x.ofCoords (x.coords hG)).h (Fin.castLE hj i) μ y‖ < 1 / 16
    rw [e0]
    refine (hfield i μ y k1).trans_le ?_
    have k2 : (2⁻¹ : ℝ) ^ (n + 1 - ((i : ℕ) + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have k3 := mul_le_mul_of_nonneg_left k2 (hρ.field_mem (i + 1) (Nat.le_add_left 1 i) i.2).1.le
    linarith only [k3, hd (i + 1)]
  · filter_upwards [h1, h2, had] with z k1 k2 k3 H hH t ht f1 f2 hs T hT
    have k4 := k3 H hH t ht f1 f2 hs
    have k5 : SmallMove G (oldSeq S n) c x.U (x.ofCoords z).A 0 α o.𝔅 :=
      ⟨hs.nonneg, hs.le, hs.gauge, hs.chart, fun μ y => ⟨(hs.mem μ y).1, (G.lieCSubmodule hG).zero_mem⟩, fun μ y a1 a2 => ⟨(hs.size μ y a1 a2).1, by
        rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; exact K.c_pos.le⟩⟩
    obtain ⟨-, k6, k7⟩ := rotation_field_of_fieldBounds K hSq k5 (W := bondsSet S Xd) (fun b hb => hb) hts hE hE1 hH ht f1 f2 hjn hρ hd hΩ h.support hblocks hrot_le hfield_le
      le_rfl k1 (h := fun i => (x.ofCoords z).h (Fin.castLE hj i)) fun i μ y hy => ⟨hhz z _ μ y, k2 i μ y hy⟩
    rw [← moveForm_of_mem (hG := hG) (S := oldSeq S n) (W := bondsSet S Xd) hH] at k6 k7
    subst hT
    exact ⟨⟨k4 _ fun y _ => rfl, k6, k7⟩, k4⟩

end OldTerm

end CoreLean.WilsonLoop

end
