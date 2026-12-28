module

public import CoreLean.WilsonLoop.Core.OpenRead
public import CoreLean.WilsonLoop.Core.StepArgJoined

@[expose] public section

/-!
# The old boundary terms at a joined pair of a later step

The domain of a new boundary term has to contain the pairs which are joined to real pairs over the sequence of any later step. At such a pair the step evaluates the terms of
the earlier scales over a representative. Here the pair is joined over a sequence with other domains than that of the step (`setDomains`), and the moves are those of the
sequence of the step.

* `OldTerm.InStep`: the sets and numbers of an old term in a step, which do not depend on the argument.
* `OldTerm.InStep.eventually_mem_ad`: the rotations of the moved arguments near a representative are admissible at the anchors.
* `OldTerm.eventually_isRead_of_joined`: at a representative of the transform by `G` of a joined pair, and near it, the function of an old term is defined.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair

local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {j n : ℕ} {h₀ : ℕ} {c C α : ℝ} {Par : Type*}

/-- **The sets and the numbers of an old term in a step**: the scale of the term, the numbers `t_*` and `E` of the forms, the radii of the term, its support in the blocks of
the move, and the anchors of the relic regions `i : I` on whose pending variables it depends, with the scales `m i`, the sets `Za i` of the anchor conditions, read on the set `X` of the term, and the radii `ϑ i`. A rotation with these radii at the
anchors is admissible for the term. -/
structure OldTerm.InStep (o : OldTerm N S n Par) (c C : ℝ) (X Xd Zs : Set (Tor (ellT S.L S.mT))) (ts E : ℝ) (rb : BoundaryRadii)
    (Ωb : ℕ → Finset (Site (SequenceAverages.N0 (oldSeq S n)))) {I : Type*} (anchors : I → Finset (Site (SequenceAverages.N0 (oldSeq S n)))) (m : I → ℕ)
    (Za : I → Set (Tor (ellT S.L S.mT))) (θmv ϑ : I → ℝ) : Prop where
  j_le : o.j ≤ n
  ts_le : ts ≤ c
  E_pos : 0 < E
  E_le_half : E ≤ 1 / 2
  radii : rb.IsValid o.j
  field_le : ∀ i, rb.field i ≤ 1 / 16
  rotation_pos : ∀ i, 1 ≤ i → i ≤ n + 1 → 0 < rb.rotation i
  domains : ∀ i ≤ n + 1, ∀ y, y ∈ Ωb i ↔ S.ef y ∈ S.Ω i
  support_blocks : ∀ y ∈ o.B.support o.X, y ∈ blockSet (oldSeq S n) o.𝔅
  bonds : ∀ (i : Fin o.j) μ y, (μ, y) ∈ o.geo.boundaryBondsIn o.Sd (o.B.support o.X) (i + 1) →
    SFCov.ups (hS (oldSeq S n)) (oldSeq S n).mT (oldSeq S n).k i (crd (oldSeq S n) i ((oldSeq S n).ef y)) = y
  rotation_le : ∀ i, 1 ≤ i → i ≤ o.j → 16 * (C * (ts / (S.L : ℝ) ^ (n - i))) ≤ rb.rotation i * 2⁻¹ ^ (n - i)
  move_le : ∀ i, i + 1 ≤ o.j → 8 * (C * (ts * E / (S.L : ℝ) ^ (n - (i + 1)))) ≤ 3 * (rb.field (i + 1) * 2⁻¹ ^ (n + 1 - (i + 1)))
  one_le : ∀ i, 1 ≤ m i
  le : ∀ i, m i ≤ n
  near : ∀ i, ∀ z ∈ Za i, ∀ w ∈ X, dist w z ≤ 2 * a0 S → w ∈ Zs
  anchor_move_le : ∀ i, 8 * (ts * E) * (4 / S.L) ^ (n - m i) ≤ θmv i
  anchor_mem : ∀ i, ∀ y ∈ anchors i, y ∈ o.B.support o.X
  anchors_subset : ∀ i, anchors i ⊆ o.An
  block : ∀ i, ∀ y ∈ anchors i, ∃ p : BPt (oldSeq S n), p.val.1 = m i ∧ (oldSeq S n).ef y ∈ (oldSeq S n).Δy p.val ∧
    ∀ z : Site (SequenceAverages.N0 S), S.ef z ∈ (oldSeq S n).Δy p.val → z ∈ fineSet S Zs
  radius_pos : ∀ i, 0 < ϑ i
  radius_le : ∀ i, ϑ i ≤ 1
  anchor_rotation_le : ∀ i, 4 * (C * (ts * E / (S.L : ℝ) ^ (n - m i))) ≤ ϑ i
  admissible : ∀ r' : Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ i, ∀ y ∈ anchors i, AnchorBound (r' y) (ϑ i)) → r' ∈ o.ad

variable {o : OldTerm N S n Par} {hj : o.j ≤ j} {fl : ScaleForms N (SequenceAverages.N0 S)} {p : Par} {X Xd Zs : Set (Tor (ellT S.L S.mT))} {β ts E : ℝ} {rb : BoundaryRadii}
  {Ωb : ℕ → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {I : Type*} {anchors : I → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {m : I → ℕ}
  {Za : I → Set (Tor (ellT S.L S.mT))} {θmv ϑ : I → ℝ}

/-- **The rotations of the moved arguments near a representative are admissible at the anchors**, if the rotation of the representative is within `4ϑ i/7` of the identity
there. -/
theorem OldTerm.InStep.eventually_mem_ad [Finite I] (Hi : o.InStep c C X Xd Zs ts E rb Ωb anchors m Za θmv ϑ) (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hβ : 0 ≤ β)
    {x : RepArgs N (SequenceAverages.N0 S) j} (hl : x.LieForms G) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC) (hr : ∀ i, ∀ y ∈ anchors i, AnchorBound (x.r y) (4 / 7 * ϑ i)) :
    ∀ᶠ z in 𝓝 (x.coords hG), ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν y, H ν y ∈ G.lieC) → ∀ t < ts, FieldBounds S Xd n x.U β t H → FieldBounds S Zs n x.U β (t * E) H →
      SmallMove G (oldSeq S n) c x.U (x.ofCoords z).A (cutForm (bondsSet S Xd) H) α o.𝔅 → ∀ r' : Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
        (∀ y ∈ o.An, r' y = (((x.ofCoords z).moveBase hG hj).triple (S := oldSeq S n) hG (bondsSet S Xd) (o.B.support o.X)
          (o.geo.boundaryBondsIn o.Sd (o.B.support o.X)) H).2.1 y) → r' ∈ o.ad := by
  have e0 : x.ofCoords (x.coords hG) = x := RepArgs.ofCoords_coords hl.1 hl.2 hh
  have h1 : ∀ᶠ z in 𝓝 (x.coords hG), ∀ i, ∀ y : Site (SequenceAverages.N0 S), y ∈ anchors i → AnchorBound ((x.ofCoords z).r y) (37 / 64 * ϑ i) := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun y => Filter.eventually_imp_distrib_left.2 fun hy => ?_
    have k5 := RepArgs.analyticAt_r (x₀ := x) (x.coords hG) y
    have k6 := hr i y hy
    rw [← e0] at k6
    have k7 : 4 / 7 * ϑ i < 37 / 64 * ϑ i := by linarith only [Hi.radius_pos i]
    exact (((k5.1.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const (k6.1.trans_lt k7)).and
      ((k5.2.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const (k6.2.trans_lt k7))).mono fun z hz => ⟨hz.1.le, hz.2.le⟩
  filter_upwards [h1] with z hz H hH t ht f1 f2 hs r' hr'
  refine Hi.admissible r' fun i y hy => ?_
  rw [hr' y (Hi.anchors_subset i hy)]
  have h2 := anchorBound_of_fieldBounds K hSq hs (Hi.anchor_mem i y hy) (Hi.support_blocks y (Hi.anchor_mem i y hy)) (Hi.one_le i) (Hi.le i) (Hi.block i y hy) hβ f1.nonneg ht
    Hi.ts_le Hi.E_pos.le (Hi.E_le_half.trans (by norm_num)) f2 (Hi.radius_le i) (Hi.anchor_rotation_le i) (hz i y hy)
  rw [← moveForm_of_mem (hG := hG) (S := oldSeq S n) (W := bondsSet S Xd) hH] at h2
  exact h2

variable {R' : ℕ} {hR' : 1 ≤ R'} {Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {h0 : Ω' 0 = univ} {h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j} {h2 : ∀ j, S.k < j → Ω' j = ∅}
  {h3 : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
    C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c}
  {h4 : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty → ((R' * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))}

set_option hygiene false in
local notation "S'" => setDomains S R' hR' Ω' h0 h1 h2 h3 h4

omit [NeZero N] in
/-- The numbers of a form read the lattice only, not the domains of the sequence. -/
theorem fieldBounds_setDomains {X : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)} {b : ℝ} {H : Form1 N (SequenceAverages.N0 S)}
    (h : FieldBounds S X n V β b H) : FieldBounds (S') X n V β b H := ⟨h.sup, h.grad, h.holder⟩

variable {Q : PairSetting hG (S')} {ρ : StepRadii} {𝓡 : Set (Root (S') N)} {P : PairData (S') N} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}

/-- **The function of an old term is defined at a representative of the transform of a joined pair, and near it.** The pair `P` is joined over another sequence than that of the
step, and the domain of the term contains the moved pairs with every admissible rotation and boundary field (`hcont`). The representative `x` has the fields of `P`, transformed
by `u`, on the blocks and on the sets of the forms. -/
theorem OldTerm.eventually_isRead_of_joined [Finite I] (Hi : o.InStep c C X Xd Zs ts E rb Ωb anchors m Za θmv ϑ) (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n))
    (hle : G.carrier ≤ G.complexified) (hnk : n ≤ S.k) (hbig : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    {𝒟 : Set (Finset o.π.Idx)} {𝔘 : (X : Finset o.π.Idx) → Set (PairOn N (o.B.support X))}
    {adm : Finset o.π.Idx → Set (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} (hB : o.B.IsBoundaryShape G 𝒟 𝔘 Ωb rb o.geo o.Sd adm) (hX : o.X ∈ 𝒟)
    (had : adm o.X = o.ad) (hint : o.B.InteriorLocal o.X) (hAn : o.An ⊆ o.B.support o.X) (hO : o.B.HasOpenDomains G 𝒟 Ωb rb o.geo o.Sd adm)
    -- the joined pair, its rotation, and its boundary field
    (M : MovePair Q ρ 𝓡 P n o.j Ω X Xd ts E) {A : Form1 N (SequenceAverages.N0 S)}
    (hUb : ∀ μ y, y ∈ o.B.support o.X → y + unit _ μ ∈ o.B.support o.X → P.Ub μ y = moveC P.U (aC S • A) μ y)
    (hs : SmallMove G (oldSeq S n) c P.U A 0 α o.𝔅)
    (hblocks : ∀ (i : Fin o.j) μ y, (μ, y) ∈ o.geo.boundaryBondsIn o.Sd (o.B.support o.X) (i + 1) → ∃ p₁ p₂ : BPt (oldSeq S n),
      MoveBlocks (oldSeq S n) P.U α o.𝔅 i p₁ p₂ μ (crd (oldSeq S n) i ((oldSeq S n).ef y)) ∧ ∀ ν z, (ν, z) ∈ bondsSet S Xd →
        z ∈ twoBlocks (oldSeq S n) p₁ p₂ → z + unit _ ν ∈ twoBlocks (oldSeq S n) p₁ p₂ → z ∈ fineSet S Zs ∧ z + unit _ ν ∈ fineSet S Zs)
    (hcont : ∀ 𝔄 : Form1 N (SequenceAverages.N0 S), PairData.IsJoined Q ρ 𝓡 .strict (P.move hG o.j Ω X 𝔄 0) → (P.move hG o.j Ω X 𝔄 0).HasRoom Q ρ n (ρ.θ * ρ.β / 8) Zs →
      (∀ i, AnchorMove (S') (m i) X (Za i) P.U 𝔄 (θmv i * 4⁻¹ ^ (n - m i))) → ∀ (r' : Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (h' : Fin o.j → Form1 N (SequenceAverages.N0 (oldSeq S n))), IsRotation G Ωb rb o.j (o.B.support o.X) r' → (∀ i, ∀ y ∈ anchors i, AnchorBound (r' y) (ϑ i)) →
          IsBoundaryField G rb o.j (o.geo.boundaryBondsIn o.Sd (o.B.support o.X)) h' →
            (pairRestrict (o.B.support o.X) ((P.move hG o.j Ω X 𝔄 0).Ub, (P.move hG o.j Ω X 𝔄 0).J), r', h') ∈ o.B.domain o.X fl p)
    {r : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : Fin j → Form1 N (SequenceAverages.N0 S)}
    (hrot : IsRotation (n := SequenceAverages.N0 (oldSeq S n)) G Ωb ⟨rb.rotation, 1, rb.field⟩ (n + 1) (o.B.support o.X) r) (hra : ∀ i, ∀ y ∈ anchors i, AnchorBound (r y) (4 / 7 * ϑ i))
    (hfield : ∀ (i : Fin o.j) μ y, (μ, y) ∈ o.geo.boundaryBondsIn o.Sd (o.B.support o.X) (i + 1) → h (Fin.castLE hj i) μ y ∈ G.lieC ∧
      ‖h (Fin.castLE hj i) μ y‖ < rb.field (i + 1) * (1 + 1 * 2⁻¹ ^ (n + 1 - (i + 1))) / 2)
    -- the representative
    {x : RepArgs N (SequenceAverages.N0 S) j} (hb : x.IsBase G) (hl : x.LieForms G) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC)
    {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ y, u y ∈ G.carrier)
    (hxV : ∀ μ y, (μ, y) ∈ bondsSet S Xd ∪ bondsSet S Zs → x.U μ y = P.U.gauge u μ y)
    (hxU : ∀ μ y, y ∈ blockSet (oldSeq S n) o.𝔅 → y + unit _ μ ∈ blockSet (oldSeq S n) o.𝔅 → x.U μ y = P.U.gauge u μ y ∧ x.A μ y = Ad (u y) (A μ y))
    (hxJ : ∀ μ y, IsInteriorBond (oldSeq S n) (o.B.support o.X : Set (Site (SequenceAverages.N0 (oldSeq S n)))) μ y → x.current (aC S) μ y = Ad (u y) (P.J μ y))
    (hxr : ∀ y ∈ o.B.support o.X, x.r y = u y * r y)
    (hxh : ∀ (i : Fin o.j) μ y, (μ, y) ∈ o.geo.boundaryBondsIn o.Sd (o.B.support o.X) (i + 1) → x.h (Fin.castLE hj i) μ y = Ad (u y) (h (Fin.castLE hj i) μ y))
    (hsx : SmallMove G (oldSeq S n) c x.U x.A 0 α o.𝔅)
    (hAs : ∀ μ y, y ∈ blockSet (oldSeq S n) o.𝔅 → y + unit _ μ ∈ blockSet (oldSeq S n) o.𝔅 → vectorBlockSpacing (oldSeq S n) y * ‖x.A μ y‖ < c)
    (hura : ∀ i, ∀ y ∈ anchors i, AnchorBound (u y * r y) (4 / 7 * ϑ i)) {ts' : ℝ} (hts' : ts' < ts) :
    ∀ᶠ z in 𝓝 (x.coords hG), o.IsRead hG hj c α fl p Xd Zs Q.βd ts' E (x.ofCoords z) := by
  have hE1 : E ≤ 1 := Hi.E_le_half.trans (by norm_num)
  have hEx : ∀ i, ∀ y ∈ anchors i, AnchorBound (x.r y) (4 / 7 * ϑ i) := fun i y hy => by rw [hxr y (Hi.anchor_mem i y hy)]; exact hura i y hy
  have hadx := Hi.eventually_mem_ad (α := α) (hj := hj) (hG := hG) (β := Q.βd) K hSq Q.βd_pos.le hl hh hEx
  -- the data over the joined pair
  obtain ⟨e, he⟩ : ∃ e : MoveBase N (SequenceAverages.N0 (oldSeq S n)) o.j, e = ⟨P.U, A, P.J - CoreLean.current (aC S) hG P.Ub, r, fun i => h (Fin.castLE hj i)⟩ := ⟨_, rfl⟩
  have hdom : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ t < ts, FieldBounds S Xd n P.U Q.βd t H → FieldBounds S Zs n P.U Q.βd (t * E) H →
      SmallMove G (oldSeq S n) c e.U e.A (cutForm (bondsSet S Xd) H) α o.𝔅 ∧
        e.triple (S := oldSeq S n) hG (bondsSet S Xd) (o.B.support o.X) (o.geo.boundaryBondsIn o.Sd (o.B.support o.X)) H ∈ o.B.domain o.X fl p := by
    intro H hH t ht f1 f2
    have ht0 := f1.nonneg
    obtain ⟨k1, k2, k3⟩ := rotation_field_of_fieldBounds K hSq hs (W := bondsSet S Xd) (fun b hb => hb) Hi.ts_le Hi.E_pos.le hE1 hH ht f1 f2 Hi.j_le Hi.radii Hi.field_le Hi.domains
      Hi.support_blocks hblocks Hi.rotation_le Hi.move_le (by norm_num) hrot (h := fun i => h (Fin.castLE hj i)) hfield
    have k4 : ∀ i, ∀ y ∈ anchors i, AnchorBound (moveRotation (oldSeq S n) P.U A (cutForm (bondsSet S Xd) H) (o.B.support o.X) r y) (ϑ i) := fun i y hy =>
      anchorBound_of_fieldBounds K hSq k1 (Hi.anchor_mem i y hy) (Hi.support_blocks y (Hi.anchor_mem i y hy)) (Hi.one_le i) (Hi.le i) (Hi.block i y hy) Q.βd_pos.le ht0 ht
        Hi.ts_le Hi.E_pos.le hE1 f2 (Hi.radius_le i) (Hi.anchor_rotation_le i) ((hra i y hy).mono (by linarith only [Hi.radius_pos i]))
    have f1' := fieldBounds_setDomains (hR' := hR') (h0 := h0) (h1 := h1) (h2 := h2) (h3 := h3) (h4 := h4) f1
    have f2' := fieldBounds_setDomains (hR' := hR') (h0 := h0) (h1 := h1) (h2 := h2) (h3 := h3) (h4 := h4) f2
    have hθ0 : ∀ i, 0 ≤ θmv i * 4⁻¹ ^ (n - m i) := fun i => mul_nonneg (le_trans (mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (ht0.trans ht.le) Hi.E_pos.le)) (by positivity)) (Hi.anchor_move_le i)) (by positivity)
    have ham := fun i => M.anchorMove (Hi.le i) (Hi.near i) (Hi.anchor_move_le i) ht ht0 f2'
    have k5 := hcont _ (M.joined hH ht.le f1') (M.hasRoom Hi.E_le_half hH ht f2' ht0)
      (fun i => ⟨fun μ z hz hb => ((ham i).bond μ z hz hb).trans (by linarith only [hθ0 i]),
        fun μ ν z hz hP => ((ham i).plaq μ ν z hz hP).trans (by linarith only [hθ0 i])⟩) _ _ k2 k4 k3
    refine ⟨by rw [he]; exact k1, ?_⟩
    have e1 : moveForm hG (oldSeq S n) (bondsSet S Xd) H = cutForm (bondsSet S Xd) H := moveForm_of_mem (S := oldSeq S n) hH
    obtain ⟨V, hV⟩ : ∃ V, V = moveC (moveC P.U (aC S • A)) (aC S • cutForm (bondsSet S Xd) H) := ⟨_, rfl⟩
    have e2 : e.triple (S := oldSeq S n) hG (bondsSet S Xd) (o.B.support o.X) (o.geo.boundaryBondsIn o.Sd (o.B.support o.X)) H =
        (pairRestrict (o.B.support o.X) (V, CoreLean.current (aC S) hG V + (P.J - CoreLean.current (aC S) hG P.Ub)),
          moveRotation (oldSeq S n) P.U A (cutForm (bondsSet S Xd) H) (o.B.support o.X) r,
          moveField (oldSeq S n) P.U A (cutForm (bondsSet S Xd) H) (o.geo.boundaryBondsIn o.Sd (o.B.support o.X)) fun i => h (Fin.castLE hj i)) := by
      rw [he, hV]
      change (pairRestrict (o.B.support o.X) (moveC (moveC P.U (aC S • A)) (aC S • moveForm hG (oldSeq S n) (bondsSet S Xd) H), CoreLean.current (aC S) hG
          (moveC (moveC P.U (aC S • A)) (aC S • moveForm hG (oldSeq S n) (bondsSet S Xd) H)) + (P.J - CoreLean.current (aC S) hG P.Ub)),
        moveRotation (oldSeq S n) P.U A (moveForm hG (oldSeq S n) (bondsSet S Xd) H) (o.B.support o.X) r,
        moveField (oldSeq S n) P.U A (moveForm hG (oldSeq S n) (bondsSet S Xd) H) (o.geo.boundaryBondsIn o.Sd (o.B.support o.X)) fun i => h (Fin.castLE hj i)) = _
      rw [e1]
      rfl
    -- on the support the moved configurations agree
    have e3 : ∀ μ y, y ∈ o.B.support o.X → y + unit _ μ ∈ o.B.support o.X → V μ y = expMul (aC S) (cutForm (bondsSet S Xd) H) P.Ub μ y := fun μ y a1 a2 => by
      rw [hV]
      change expU (Complex.I • (aC S • cutForm (bondsSet S Xd) H μ y)) * moveC P.U (aC S • A) μ y = expU ((Complex.I * aC S) • cutForm (bondsSet S Xd) H μ y) * P.Ub μ y
      rw [hUb μ y a1 a2, mul_smul]
    rw [e2]
    refine (hint fl p _ _ _ _ (funext fun b => ?_) fun b hb => ?_).1.2 k5
    · refine (e3 _ _ (mem_bondsIn.1 b.2).1 (mem_bondsIn.1 b.2).2).trans ?_
      change expU ((Complex.I * aC S) • cutForm (bondsSet S Xd) H b.1.1 b.1.2) * P.Ub b.1.1 b.1.2 = expU (Complex.I • (aC S • cutForm (bondsSet S Xd) H b.1.1 b.1.2)) * P.Ub b.1.1 b.1.2
      rw [mul_smul]
    · have k6 := congrFun (congrFun (PairData.move_J_eq (S := S') P (hG := hG) (j := o.j) (Ω := Ω) (X := X) (D := P.J - CoreLean.current (aC S) hG P.Ub) (add_sub_cancel _ _).symm
        (cutForm (bondsSet S Xd) H)) b.1.1) b.1.2
      have k7 := current_congr_interior (S := oldSeq S n) hG (U := V) (U' := expMul (aC S) (cutForm (bondsSet S Xd) H) P.Ub) (fun ν z hz => e3 ν z hz.1 hz.2) hb
      exact (congrArg (· + (P.J - CoreLean.current (aC S) hG P.Ub) b.1.1 b.1.2) k7).trans k6.symm
  -- the representative is related to it
  have hcfg : ∀ μ y, y ∈ blockSet (oldSeq S n) o.𝔅 → y + unit _ μ ∈ blockSet (oldSeq S n) o.𝔅 → x.config (aC S) μ y = (moveC P.U (aC S • A)).gauge u μ y := fun μ y a1 a2 => by
    obtain ⟨b1, b2⟩ := hxU μ y a1 a2
    refine Eq.trans ?_ (congrFun (congrFun (moveC_gauge_smul (S := oldSeq S n) P.U A u) μ) y)
    change expU (Complex.I • (aC S • x.A μ y)) * x.U μ y = expU (Complex.I • (aC S • Ad (u y) (A μ y))) * P.U.gauge u μ y
    rw [b1, b2]
  have hrel : MoveRel (oldSeq S n) u 1 o.𝔅 (o.B.support o.X) (o.geo.boundaryBondsIn o.Sd (o.B.support o.X)) e (x.moveBase hG hj) := by
    rw [he]
    refine ⟨fun μ y a1 a2 => hcfg μ y a1 a2, fun μ y hy => ?_, fun y hy => (hxr y hy).trans (mul_one _).symm, hxh⟩
    have b2 := current_congr_interior (S := oldSeq S n) hG (U := x.config (aC S)) (U' := P.Ub.gauge u)
      (fun ν (z : Site (SequenceAverages.N0 S)) hz => (hcfg ν z (Hi.support_blocks _ hz.1) (Hi.support_blocks _ hz.2)).trans (congrArg (fun g : (Matrix (Fin N) (Fin N) ℂ)ˣ => u z * g * (u (z + unit (SequenceAverages.N0 S) ν))⁻¹) (hUb ν z hz.1 hz.2).symm)) hy
    change x.current (aC S) μ y - CoreLean.current (aC S) hG (x.config (aC S)) μ y = Ad (u y) (P.J μ y - CoreLean.current (aC S) hG P.Ub μ y)
    rw [hxJ μ y hy, Ad_sub]
    exact congrArg (_ - ·) (b2.trans (congrFun (congrFun (current_gauge_of_mem_carrier (aC S) hG P.Ub hu) μ) y))
  have e0 : x.ofCoords (x.coords hG) = x := RepArgs.ofCoords_coords hl.1 hl.2 hh
  have hread : o.IsRead hG hj c α fl p Xd Zs Q.βd ts E x := by
    have k := MoveBase.isRead_of_rel (hG := hG) (α := α) (F := fl) (p := p) (Ao := o.An) (Z := Xd) (Zs := Zs) (V := P.U) (V' := x.U) (β := Q.βd) (ts := ts) (ε := E)
      (W := bondsSet S Xd) (e := e) (e' := x.moveBase hG hj) K hSq hle hnk hbig hB hX hint hu hxV Hi.support_blocks
      (fun i μ y hy => by
        obtain ⟨p₁, p₂, k1, -⟩ := hblocks i μ y hy
        rw [he]
        refine ⟨⟨p₁, p₂, k1⟩, (hfield i μ y hy).1, (hfield i μ y hy).2.le.trans ?_⟩
        have k2 : (2⁻¹ : ℝ) ^ (n + 1 - ((i : ℕ) + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have k3 := mul_le_mul_of_nonneg_left k2 (Hi.radii.field_mem (i + 1) (Nat.le_add_left 1 i) i.2).1.le
        linarith only [k3, Hi.field_le (i + 1)])
      Hi.bonds hdom hrel (fun μ y a1 a2 => by rw [he]; exact (hxU μ y a1 a2).1) hsx (RepArgs.moveBase_D_mem hj hle hb hl) hb.r_mem
      (by
        have k := hadx.self_of_nhds
        rw [e0] at k
        rw [had]
        exact k) hAn
    rw [had] at k
    exact k
  refine OldTerm.eventually_isRead K hSq hle hbig hb hl hh hread hAs Hi.ts_le Hi.E_pos.le hE1 Hi.j_le Hi.radii Hi.field_le Hi.rotation_pos Hi.domains (fun i μ y hy => ?_) Hi.rotation_le
    Hi.move_le (fun y hy => ?_) (fun i μ y hy => ?_) (had ▸ hO o.X hX fl p) hadx hts'
  · obtain ⟨p₁, p₂, k1, k2⟩ := hblocks i μ y hy
    exact ⟨p₁, p₂, k1.gauge hu fun μ y a1 a2 => (hxU μ y a1 a2).1, k2⟩
  · rw [hxr y hy]
    exact hrot.gauge hle hu y hy
  · rw [hxh i μ y hy, SmallPlaquettes.norm_Ad_unitary G (hu y)]
    exact (hfield i μ y hy).2

end CoreLean.WilsonLoop

end
