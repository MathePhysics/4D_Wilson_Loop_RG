module

public import CoreLean.WilsonLoop.Core.BoundaryIdentity
public import CoreLean.WilsonLoop.Core.BoundaryInvariance
public import CoreLean.WilsonLoop.Core.RealForms

/-!
# The move of a boundary term over two representatives of related pairs

The rest of `prop:boundary-potentials-pairs`(ii) (Core, `BALABAN_CORE.tex`): the hypothesis on the terms in `BoundarySetting.boundaryPot_transform_pair` for the
functions `Φ_𝐁` of a move. The transformation `u_𝐇` and the transport `𝒯_𝐇` depend on the configuration `e^{ia₀A}U₀` and on `𝐇`, not on `U₀` and `A` separately. Hence
the arguments of a term are defined by the pair, the rotation, and the boundary field on the blocks which the term reads.

* `pairTransformation_congr_config`, `fieldTransport_congr_config`: the dependence on the configuration.
* `BoundaryFamily.apply_congr_of_agree`, `BoundaryFamily.apply_eq_of_rel`: the values of a term at two arguments which agree where the term reads them, and at two
  arguments which are related by a gauge transformation `u` of the pair and a change `s` of the rotation.
* `MoveBase`, `MoveRel`: the data over which a move is formed, and the relation of two such data.
* `MoveRel.triple_U`, `.triple_J`, `.triple_rotation`, `.triple_field`: the arguments of a term over related data are related.
* `MoveBase.fn`, `MoveBase.IsRead`, `MoveBase.fn_eq_of_rel`: the functions `Φ_𝐁` over related data correspond, at the complex forms of the family.
-/

@[expose] public section

open scoped Classical Matrix Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge RetainedUnit AverageHolo PairConcrete RetainedAdmissiblePair WalkLocal
  RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable {S : SeqDom} {π : CubeGrid (SequenceAverages.N0 S)} {j : ℕ} {P : Type*}
  {H : Form1 N (SequenceAverages.N0 S)} {W : Set (Fin 4 × Site (SequenceAverages.N0 S))}
  {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))} {u s v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {h₀ : ℕ} {c C α : ℝ}

omit [NeZero N] in
/-- The restriction to the bonds of a set commutes with the gauge transformations of a form with values in `𝔤ᶜ`. -/
theorem moveForm_AdF1 {hG : G.LieInput} (hv : ∀ x, v x ∈ G.carrier) (hH : ∀ ν x, H ν x ∈ G.lieC) :
    moveForm hG S W (AdF1 v H) = AdF1 v (moveForm hG S W H) := by
  have h1 : ∀ ν x, AdF1 v H ν x ∈ G.lieC := fun ν x =>
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (GaugeGroup.carrier_le_lieCStabilizer (hv x)) (hH ν x)
  rw [moveForm_of_mem h1, moveForm_of_mem hH]
  funext μ x
  show (if (μ, x) ∈ W then Ad (v x) (H μ x) else 0) = Ad (v x) (if (μ, x) ∈ W then H μ x else 0)
  split_ifs
  · rfl
  · exact (map_zero (AdL (v x))).symm

omit [NeZero N] in
theorem moveC_gauge_smul (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) (v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    moveC (U.gauge v) (aC S • AdF1 v A) = (moveC U (aC S • A)).gauge v := by
  refine Eq.trans ?_ (moveC_gauge U v (aC S • A))
  congr 1
  funext ν x
  exact (Ad_smul _ _ _).symm

/-! ### The dependence on the configuration -/

omit [NeZero N] in
/-- The transformation `u_𝐇` at a site of a block depends on the configuration `e^{ia₀A}U₀` and on `𝐇` on the bonds of the block. -/
theorem pairTransformation_congr_config {U₁ U₂ : Config N (SequenceAverages.N0 S)} {A₁ A₂ H₁ H₂ : Form1 N (SequenceAverages.N0 S)} (p : BPt S)
    (hU : ∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val → moveC U₁ (aC S • A₁) μ x = moveC U₂ (aC S • A₂) μ x)
    (hH : AgreesOnBlockForms S p H₁ H₂) (x : Site (SequenceAverages.N0 S)) (hx : S.ef x ∈ S.Δy p.val) :
    pairTransformation S U₁ A₁ H₁ x = pairTransformation S U₂ A₂ H₂ x := by
  refine admissibleTransformation_congr_on_determining_block S .mean p (fun i hi => (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
    (RetainedInteriorAveragesStep.level_size S (hi.trans_le p.property.1))) hU (fun μ z h1 h2 => ?_) x hx
  show expU (Complex.I • aC S • H₁ μ z) * moveC U₁ (aC S • A₁) μ z = expU (Complex.I • aC S • H₂ μ z) * moveC U₂ (aC S • A₂) μ z
  rw [hU μ z h1 h2, hH μ z h1 h2]

/-- The transport of the boundary field at a bond depends on the configuration `e^{ia₀A}U₀` and on `𝐇` on the bonds of its two blocks. -/
theorem fieldTransport_congr_config (hmT : 2 ≤ S.mT) {n : ℕ} {p₁ p₂ : BPt S} {μ : Fin 4} {y : Site (nn (hS S) S.mT S.k n)} (hb : BondBlocks S n p₁ p₂ μ y)
    {U₁ U₂ : Config N (SequenceAverages.N0 S)} {A₁ A₂ H₁ H₂ : Form1 N (SequenceAverages.N0 S)}
    (hU : ∀ ρ x, x ∈ twoBlocks S p₁ p₂ → x + unit _ ρ ∈ twoBlocks S p₁ p₂ → moveC U₁ (aC S • A₁) ρ x = moveC U₂ (aC S • A₂) ρ x)
    (hH : ∀ ρ x, x ∈ twoBlocks S p₁ p₂ → x + unit _ ρ ∈ twoBlocks S p₁ p₂ → H₁ ρ x = H₂ ρ x) (b : Matrix (Fin N) (Fin N) ℂ) :
    fieldTransport S U₁ A₁ H₁ n μ y b = fieldTransport S U₂ A₂ H₂ n μ y b := by
  have hn : n ≤ S.k := (Nat.le_succ n).trans hb.le
  unfold fieldTransport
  rw [averaged_congr_of_bondBlocks hmT hb hU, averaged_congr_of_bondBlocks hmT hb (F := moveC (moveC U₁ (aC S • A₁)) (aC S • H₁))
      (F' := moveC (moveC U₂ (aC S • A₂)) (aC S • H₂)) (fun ρ z h1 h2 => by
        show expU (Complex.I • aC S • H₁ ρ z) * moveC U₁ (aC S • A₁) ρ z = expU (Complex.I • aC S • H₂ ρ z) * moveC U₂ (aC S • A₂) ρ z
        rw [hU ρ z h1 h2, hH ρ z h1 h2]),
    pairTransformation_congr_config p₁ (fun ρ z h1 h2 => hU ρ z (Or.inl h1) (Or.inl h2)) (fun ρ z h1 h2 => hH ρ z (Or.inl h1) (Or.inl h2)) _
      (hb.subset₁ _ (ups_mem_blockN S hn y)),
    pairTransformation_congr_config p₂ (fun ρ z h1 h2 => hU ρ z (Or.inr h1) (Or.inr h2)) (fun ρ z h1 h2 => hH ρ z (Or.inr h1) (Or.inr h2)) _
      (hb.subset₂ _ (ups_mem_blockN S hn (y + unit _ μ)))]

/-! ### The values of a term at related arguments -/

section Family

variable {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))}
  {Ω : ℕ → Finset (Site (SequenceAverages.N0 S))} {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {Sd : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))}
  {adm : Finset π.Idx → Set (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} {X : Finset π.Idx}
  {F : ScaleForms N (SequenceAverages.N0 S)} {p : P}
  {t₁ t₂ : PairOn N (B.support X) × (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin j → Form1 N (SequenceAverages.N0 S))}

omit [NeZero N] in
/-- The term reads the first entry of the pair at the bonds of its support, the second at the interior bonds, the rotation at the sites, and the boundary field at the
bonds of the sets `𝖲_i` in the support. -/
theorem BoundaryFamily.apply_congr_of_agree (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo Sd adm) (hX : X ∈ 𝒟) (hint : B.InteriorLocal X)
    (hU : ∀ b, t₂.1.U b = t₁.1.U b) (hJ : ∀ b, IsInteriorBond S (B.support X : Set (Site (SequenceAverages.N0 S))) b.1.1 b.1.2 → t₂.1.J b = t₁.1.J b)
    (hr : ∀ x ∈ B.support X, t₂.2.1 x = t₁.2.1 x)
    (hh : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sd (B.support X) (i + 1) → t₂.2.2 i μ x = t₁.2.2 i μ x) :
    (t₂ ∈ B.domain X F p ↔ t₁ ∈ B.domain X F p) ∧ B X t₂.1 F p t₂.2.1 t₂.2.2 = B X t₁.1 F p t₁.2.1 t₁.2.2 := by
  obtain ⟨a1, b1⟩ := hint F p t₂.1 t₁.1 t₂.2.1 t₂.2.2 (funext hU) hJ
  obtain ⟨a2, b2⟩ := hB.rotation_local X hX F p t₁.1 t₂.2.2 t₂.2.1 t₁.2.1 hr
  obtain ⟨a3, b3⟩ := hB.boundary_local X hX F p t₁.1 t₁.2.1 t₂.2.2 t₁.2.2 hh
  exact ⟨a1.trans (a2.trans a3), b1.trans (b2.trans b3)⟩

omit [NeZero N] in
/-- **The values of a term at related arguments agree**: the pair and the boundary field of the second are the transforms by `u` of those of the first, and its rotation
is `urs`. Here `s` keeps the fluctuation fields on the support and is `1` at the anchors, and either `u = 1`, or the arguments are real. -/
theorem BoundaryFamily.apply_eq_of_rel (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo Sd adm) (hX : X ∈ 𝒟) (hint : B.InteriorLocal X)
    {anchors : Finset π.Idx → Finset (Site (SequenceAverages.N0 S))} (hrot : B.ReadsRotatedFields G 𝒟 anchors) (hAn : anchors X ⊆ B.support X)
    (h₁ : t₁ ∈ B.domain X F p) (h₂ : t₂ ∈ B.domain X F p) (hu : ∀ x, u x ∈ G.carrier) (hs : ∀ x, s x ∈ G.carrier)
    (hU : ∀ b, t₂.1.U b = (t₁.1.gauge u).U b)
    (hJ : ∀ b, IsInteriorBond S (B.support X : Set (Site (SequenceAverages.N0 S))) b.1.1 b.1.2 → t₂.1.J b = (t₁.1.gauge u).J b)
    (hr : ∀ x ∈ B.support X, t₂.2.1 x = u x * t₁.2.1 x * s x)
    (hh : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sd (B.support X) (i + 1) → t₂.2.2 i μ x = Ad (u x) (t₁.2.2 i μ x))
    (hF : ∀ i, 1 ≤ i → i ≤ j → ∀ μ, ∀ x ∈ B.support X, Ad (s x) (F i μ x) = F i μ x) (hsA : ∀ y ∈ anchors X, s y = 1)
    (hreal : u = 1 ∨ ((∀ b, t₁.1.U b ∈ G.carrier) ∧
      (∀ b, IsInteriorBond S (B.support X : Set (Site (SequenceAverages.N0 S))) b.1.1 b.1.2 → t₁.1.J b ∈ G.lie) ∧ (∀ x ∈ B.support X, t₁.2.1 x ∈ G.carrier) ∧
      (∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sd (B.support X) (i + 1) → t₁.2.2 i μ x ∈ G.lie) ∧ (∀ i μ x, F i μ x ∈ G.lie) ∧
      ∀ r' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y ∈ anchors X, r' y = t₂.2.1 y) → r' ∈ adm X)) :
    B X t₂.1 F p t₂.2.1 t₂.2.2 = B X t₁.1 F p t₁.2.1 t₁.2.2 := by
  rcases hreal with rfl | ⟨k1, k2, k3, k4, k5, k6⟩
  · obtain ⟨a1, b1⟩ := BoundaryFamily.apply_congr_of_agree (F := F) (p := p) (t₁ := (t₁.1, t₁.2.1 * s, t₁.2.2)) hB hX hint
      (fun b => (hU b).trans (by rw [PairOn.gauge_one])) (fun b hb => (hJ b hb).trans (by rw [PairOn.gauge_one]))
      (fun x hx => (hr x hx).trans (by rw [Pi.one_apply, one_mul]; rfl)) (fun i μ x hx => (hh i μ x hx).trans (by rw [Pi.one_apply, Ad_one]))
    exact b1.trans (hrot X hX F p t₁.1 t₁.2.1 s t₁.2.2 hs h₁ (a1.1 h₂) hF hsA)
  · -- the first arguments with the values which the term does not read replaced by `0` and `1`
    obtain ⟨t₀, e0⟩ : ∃ t₀ : PairOn N (B.support X) × (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin j → Form1 N (SequenceAverages.N0 S)),
        t₀ = (⟨t₁.1.U, fun b => if IsInteriorBond S (B.support X : Set (Site (SequenceAverages.N0 S))) b.1.1 b.1.2 then t₁.1.J b else 0⟩,
          fun x => if x ∈ B.support X then t₁.2.1 x else 1, fun (i : Fin j) μ x => if (μ, x) ∈ geo.boundaryBondsIn Sd (B.support X) (i + 1) then t₁.2.2 i μ x else 0) := ⟨_, rfl⟩
    have g1 : ∀ b, t₀.1.U b = t₁.1.U b := fun b => by rw [e0]
    have g2 : ∀ b, IsInteriorBond S (B.support X : Set (Site (SequenceAverages.N0 S))) b.1.1 b.1.2 → t₀.1.J b = t₁.1.J b := fun b hb => by
      rw [e0]; exact ite_eq_left hb
    have g3 : ∀ x ∈ B.support X, t₀.2.1 x = t₁.2.1 x := fun x hx => by rw [e0]; exact ite_eq_left hx
    have g4 : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sd (B.support X) (i + 1) → t₀.2.2 i μ x = t₁.2.2 i μ x := fun i μ x hx => by
      rw [e0]; exact ite_eq_left hx
    have hre : BoundaryFamily.IsRealArg G t₀.1 F t₀.2.1 t₀.2.2 := by
      rw [e0]
      refine ⟨fun b => ⟨k1 b, ?_⟩, k5, fun x => ?_, fun i μ x => ?_⟩
      · show (if _ then t₁.1.J b else 0) ∈ G.lie
        split_ifs with hb
        exacts [k2 b hb, G.zero_mem_lie]
      · show (if _ then t₁.2.1 x else 1) ∈ G.carrier
        split_ifs with hx
        exacts [k3 x hx, G.carrier.one_mem]
      · show (if _ then t₁.2.2 i μ x else 0) ∈ G.lie
        split_ifs with hx
        exacts [k4 i μ x hx, G.zero_mem_lie]
    obtain ⟨a1, b1⟩ := BoundaryFamily.apply_congr_of_agree (F := F) (p := p) hB hX hint g1 g2 g3 g4
    have hd := hB.gauge_mem X hX F p t₀ (a1.2 h₁) u hu (k6 _ fun y hy => by
      rw [hr y (hAn hy), hsA y hy, mul_one, Pi.mul_apply, g3 y (hAn hy)])
    have hv := hB.gauge_invariant X hX F p t₀ (a1.2 h₁) hre u hu hd
    obtain ⟨a2, b2⟩ := BoundaryFamily.apply_congr_of_agree (F := F) (p := p) (t₁ := (t₀.1.gauge u, u * t₀.2.1 * s, adForms u t₀.2.2)) (t₂ := t₂) hB hX hint
      (fun b => (hU b).trans (congrArg (fun M => u b.1.2 * M * (u (b.1.2 + unit _ b.1.1))⁻¹) (g1 b).symm))
      (fun b hb => (hJ b hb).trans (congrArg (Ad (u b.1.2)) (g2 b hb).symm))
      (fun x hx => (hr x hx).trans (congrArg (fun M => u x * M * s x) (g3 x hx).symm)) (fun i μ x hx => (hh i μ x hx).trans (congrArg (Ad (u x)) (g4 i μ x hx).symm))
    exact b2.trans ((hrot X hX F p (t₀.1.gauge u) (u * t₀.2.1) s (adForms u t₀.2.2) hs hd (a2.1 h₂) hF hsA).trans (hv.trans b1))

end Family

/-! ### The arguments of a term over related data -/

/-- **The data over which a move is formed**: the gauge field `U₀` and the form `A` with the configuration `e^{ia₀A}U₀`, the difference `D` of the second entry and the
current of this configuration, the rotation `r`, and the boundary field `h`. -/
structure MoveBase (N n j : ℕ) where
  U : Config N n
  A : Form1 N n
  D : Form1 N n
  r : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ
  h : Fin j → Form1 N n

namespace MoveBase

/-- The arguments of a term along the move over the data. -/
def triple (hG : G.LieInput) (e : MoveBase N (SequenceAverages.N0 S) j) (W : Set (Fin 4 × Site (SequenceAverages.N0 S))) (Y : Finset (Site (SequenceAverages.N0 S)))
    (Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))) (H : Form1 N (SequenceAverages.N0 S)) :
    PairOn N Y × (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin j → Form1 N (SequenceAverages.N0 S)) :=
  boundaryTriple hG e.U e.A e.D W Y Sb e.r e.h H

/-- The configuration `e^{ia₀A}U₀` of the data. -/
def config (S : SeqDom) (e : MoveBase N (SequenceAverages.N0 S) j) : Config N (SequenceAverages.N0 S) := moveC e.U (aC S • e.A)

end MoveBase

/-- **Related data**: on the bonds of the blocks of `𝔅` the configuration of the second is the transform by `u` of that of the first; the same holds for the form `D` at
the interior bonds of `Y` and for the boundary field at the bonds of `Sb`; and at the sites of `Y` the rotations are `r` and `urs`. -/
structure MoveRel (S : SeqDom) (u s : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔅 : Set (BPt S)) (Y : Finset (Site (SequenceAverages.N0 S)))
    (Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))) (e e' : MoveBase N (SequenceAverages.N0 S) j) : Prop where
  config : ∀ μ x, x ∈ blockSet S 𝔅 → x + unit _ μ ∈ blockSet S 𝔅 → e'.config S μ x = (e.config S).gauge u μ x
  current : ∀ μ x, IsInteriorBond S (Y : Set (Site (SequenceAverages.N0 S))) μ x → e'.D μ x = Ad (u x) (e.D μ x)
  rotation : ∀ x ∈ Y, e'.r x = u x * e.r x * s x
  field : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → e'.h i μ x = Ad (u x) (e.h i μ x)

namespace MoveRel

variable {𝔅 : Set (BPt S)} {Y : Finset (Site (SequenceAverages.N0 S))} {e e' : MoveBase N (SequenceAverages.N0 S) j}

omit [NeZero N] in
/-- The moved configurations are related on the blocks. -/
theorem moved (R : MoveRel S u s 𝔅 Y Sb e e') {hG : G.LieInput} (hu : ∀ x, u x ∈ G.carrier) (hH : ∀ ν x, H ν x ∈ G.lieC) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (h0 : x ∈ blockSet S 𝔅) (h1 : x + unit _ μ ∈ blockSet S 𝔅) :
    moveC (moveC e'.U (aC S • e'.A)) (aC S • moveForm hG S W (AdF1 u H)) μ x =
      (moveC (moveC e.U (aC S • e.A)) (aC S • moveForm hG S W H)).gauge u μ x := by
  have h2 := moveC_gauge_smul (e.config S) (moveForm hG S W H) u
  refine Eq.trans ?_ (congrFun (congrFun h2 μ) x)
  rw [moveForm_AdF1 hu hH]
  exact congrArg (expU (Complex.I • (aC S • AdF1 u (moveForm hG S W H)) μ x) * ·) (R.config μ x h0 h1)

omit [NeZero N] in
theorem triple_U (R : MoveRel S u s 𝔅 Y Sb e e') {hG : G.LieInput} (hu : ∀ x, u x ∈ G.carrier) (hH : ∀ ν x, H ν x ∈ G.lieC) (hY : ∀ x ∈ Y, x ∈ blockSet S 𝔅)
    (b : bondsIn Y) : (e'.triple hG W Y Sb (AdF1 u H)).1.U b = ((e.triple hG W Y Sb H).1.gauge u).U b :=
  R.moved hu hH (hY _ (mem_bondsIn.1 b.2).1) (hY _ (mem_bondsIn.1 b.2).2)

theorem triple_J (R : MoveRel S u s 𝔅 Y Sb e e') {hG : G.LieInput} (hu : ∀ x, u x ∈ G.carrier) (hH : ∀ ν x, H ν x ∈ G.lieC) (hY : ∀ x ∈ Y, x ∈ blockSet S 𝔅)
    (b : bondsIn Y) (hb : IsInteriorBond S (Y : Set (Site (SequenceAverages.N0 S))) b.1.1 b.1.2) :
    (e'.triple hG W Y Sb (AdF1 u H)).1.J b = ((e.triple hG W Y Sb H).1.gauge u).J b := by
  show CoreLean.current (aC S) hG (moveC (moveC e'.U (aC S • e'.A)) (aC S • moveForm hG S W (AdF1 u H))) b.1.1 b.1.2 + e'.D b.1.1 b.1.2 =
    Ad (u b.1.2) (CoreLean.current (aC S) hG (moveC (moveC e.U (aC S • e.A)) (aC S • moveForm hG S W H)) b.1.1 b.1.2 + e.D b.1.1 b.1.2)
  rw [current_congr_interior hG (fun ν x hx => R.moved hu hH (hY _ hx.1) (hY _ hx.2)) hb, current_gauge_of_mem_carrier _ hG _ hu, R.current _ _ hb, Ad_add]
  rfl

omit [NeZero N] in
theorem triple_rotation (R : MoveRel S u s 𝔅 Y Sb e e') (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ S) {hG : G.LieInput} (hu : ∀ x, u x ∈ G.carrier)
    (hH : ∀ ν x, H ν x ∈ G.lieC) (hY : ∀ x ∈ Y, x ∈ blockSet S 𝔅) (hs : SmallMove G S c e.U e.A (moveForm hG S W H) α 𝔅) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ Y) :
    (e'.triple hG W Y Sb (AdF1 u H)).2.1 x = u x * (e.triple hG W Y Sb H).2.1 x * s x := by
  have h1 := pairTransformation_congr_config (U₁ := e'.U) (U₂ := e.U.gauge u) (A₁ := e'.A) (A₂ := gaugeForm S u e.A) (H₁ := gaugeForm S u (moveForm hG S W H))
    (H₂ := gaugeForm S u (moveForm hG S W H)) (determiningBlockOfFine S x) (fun μ z h1 h2 => by
      exact (R.config μ z (mem_blockSet (hY x hx) h1) (mem_blockSet (hY x hx) h2)).trans (congrFun (congrFun (moveC_gauge_smul e.U e.A u) μ) z).symm) (fun _ _ _ _ => rfl) x (mem_determiningBlockOfFine S x)
  rw [(K.gauge S hSq e.U e.A _ α 𝔅 hs u hu).1 x (hY x hx)] at h1
  show (moveGauge S e'.U e'.A (moveForm hG S W (AdF1 u H)) Y x)⁻¹ * e'.r x = u x * ((moveGauge S e.U e.A (moveForm hG S W H) Y x)⁻¹ * e.r x) * s x
  rw [moveForm_AdF1 hu hH, moveGauge_of_mem _ _ _ hx, moveGauge_of_mem _ _ _ hx, R.rotation x hx]
  refine (congrArg (fun M => M⁻¹ * (u x * e.r x * s x)) h1).trans ?_
  group

theorem triple_field (R : MoveRel S u s 𝔅 Y Sb e e') (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ S) {hG : G.LieInput} (hu : ∀ x, u x ∈ G.carrier)
    (hH : ∀ ν x, H ν x ∈ G.lieC) (hs : SmallMove G S c e.U e.A (moveForm hG S W H) α 𝔅) {i : Fin j} {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : (μ, x) ∈ Sb (i + 1)) (hups : SFCov.ups (hS S) S.mT S.k i (crd S i (S.ef x)) = x) {p₁ p₂ : BPt S}
    (hB : MoveBlocks S e.U α 𝔅 i p₁ p₂ μ (crd S i (S.ef x))) :
    (e'.triple hG W Y Sb (AdF1 u H)).2.2 i μ x = Ad (u x) ((e.triple hG W Y Sb H).2.2 i μ x) := by
  have h1 := fieldTransport_congr_config hSq.mT_le hB.toBondBlocks (U₁ := e'.U) (U₂ := e.U.gauge u) (A₁ := e'.A) (A₂ := gaugeForm S u e.A)
    (H₁ := gaugeForm S u (moveForm hG S W H)) (H₂ := gaugeForm S u (moveForm hG S W H)) (fun ρ z h1 h2 => by
      exact (R.config ρ z (hB.subset h1) (hB.subset h2)).trans (congrFun (congrFun (moveC_gauge_smul e.U e.A u) ρ) z).symm) (fun _ _ _ _ => rfl) (Ad (u x) (e.h i μ x))
  have h2 := (K.gauge S hSq e.U e.A _ α 𝔅 hs u hu).2 i p₁ p₂ μ _ hB (e.h i μ x)
  rw [hups] at h2
  show (if (μ, x) ∈ Sb (i + 1) then fieldTransport S e'.U e'.A (moveForm hG S W (AdF1 u H)) i μ (crd S i (S.ef x)) (e'.h i μ x) else e'.h i μ x) =
    Ad (u x) (if (μ, x) ∈ Sb (i + 1) then fieldTransport S e.U e.A (moveForm hG S W H) i μ (crd S i (S.ef x)) (e.h i μ x) else e.h i μ x)
  rw [ite_eq_left hx, ite_eq_left hx, moveForm_AdF1 hu hH, R.field i μ x hx]
  exact h1.trans h2

end MoveRel

/-! ### The functions of the term -/

section Function

variable {n : ℕ} {π : CubeGrid (SequenceAverages.N0 (oldSeq S n))} {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)}
  {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))}
  {Ω : ℕ → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {ρ : BoundaryRadii} {geo : BoundaryGeometry π}
  {Sd : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n)))}
  {adm : Finset π.Idx → Set (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} {X : Finset π.Idx}
  {W : Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n)))}

/-- The function `Φ_𝐁` over the data `e`, for the domain `X`. -/
def MoveBase.fn (hG : G.LieInput) (B : BoundaryFamily N π j P) (geo : BoundaryGeometry π) (Sd : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n))))
    (X : Finset π.Idx) (F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))) (p : P) (W : Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n))))
    (e : MoveBase N (SequenceAverages.N0 (oldSeq S n)) j) (H : Form1 N (SequenceAverages.N0 (oldSeq S n))) : ℂ :=
  boundaryMoveFn (S := oldSeq S n) hG B X F p e.U e.A e.D W (geo.boundaryBondsIn Sd (B.support X)) e.r e.h H

/-- **What the function `Φ_𝐁` over the data `e` uses** at the forms with numbers less than `t_*`, on the inner set less than `t_*E`: the move is small on the blocks of
`𝔅`, which contain the support; the arguments lie in the domain of the term, and every rotation which agrees with theirs at the anchors `Ao` lies in the set `ad`; and the bonds of the boundary field start at points of the lattices of their scales and
have their two blocks in `𝔅`. -/
structure MoveBase.IsRead (hG : G.LieInput) (c α : ℝ) (𝔅 : Set (BPt (oldSeq S n))) (B : BoundaryFamily N π j P) (geo : BoundaryGeometry π)
    (Sd : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n)))) (X : Finset π.Idx) (F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))) (p : P)
    (W : Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n)))) (Ao : Finset (Site (SequenceAverages.N0 (oldSeq S n))))
    (ad : Set (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)) (Z Zs : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (β ts E : ℝ)
    (e : MoveBase N (SequenceAverages.N0 (oldSeq S n)) j) : Prop where
  support : ∀ x ∈ B.support X, x ∈ blockSet (oldSeq S n) 𝔅
  D_mem : ∀ ν x, e.D ν x ∈ G.lieC
  r_mem : ∀ x, e.r x ∈ G.complexified
  field : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sd (B.support X) (i + 1) →
    (∃ p₁ p₂ : BPt (oldSeq S n), MoveBlocks (oldSeq S n) e.U α 𝔅 i p₁ p₂ μ (crd (oldSeq S n) i ((oldSeq S n).ef x))) ∧ e.h i μ x ∈ G.lieC ∧ ‖e.h i μ x‖ ≤ 1 / 16
  bonds : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sd (B.support X) (i + 1) →
    SFCov.ups (hS (oldSeq S n)) (oldSeq S n).mT (oldSeq S n).k i (crd (oldSeq S n) i ((oldSeq S n).ef x)) = x
  dom : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ t < ts, FieldBounds S Z n V β t H → FieldBounds S Zs n V β (t * E) H →
    SmallMove G (oldSeq S n) c e.U e.A (cutForm W H) α 𝔅 ∧
      e.triple hG W (B.support X) (geo.boundaryBondsIn Sd (B.support X)) H ∈ B.domain X F p ∧
        ∀ r' : Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (∀ y ∈ Ao, r' y = (e.triple hG W (B.support X) (geo.boundaryBondsIn Sd (B.support X)) H).2.1 y) → r' ∈ ad

/-- **The functions `Φ_𝐁` over related data correspond** (`prop:boundary-potentials-pairs`(ii)): `Φ'_𝐁(Ad_u𝐇) = Φ_𝐁(𝐇)` at the complex forms `𝐇` for which `𝐇` and
`Ad_u𝐇` have the numbers of the step for the first and the second data. Either `u = 1`, or the pair, the rotation, and the boundary field of the first data are real on
the sets on which the term reads them; then the equality is first proved at the real forms `𝐇`. -/
theorem MoveBase.fn_eq_of_rel (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hG : G.LieInput) (hle : G.carrier ≤ G.complexified)
    (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo Sd adm) (hX : X ∈ 𝒟) (hint : B.InteriorLocal X)
    {anchors : Finset π.Idx → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} (hrot : B.ReadsRotatedFields G 𝒟 anchors) (hAn : anchors X ⊆ B.support X)
    {F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))} {p : P} {𝔅 : Set (BPt (oldSeq S n))} {Z Zs : Set (Tor (ellT S.L S.mT))}
    {V V' : Config N (SequenceAverages.N0 S)} (hV : ∀ μ x, V μ x ∈ G.carrier) (hV' : ∀ μ x, V' μ x ∈ G.carrier) {β ts E : ℝ} (hE : 0 < E)
    {e e' : MoveBase N (SequenceAverages.N0 (oldSeq S n)) j} (he : e.IsRead hG c α 𝔅 B geo Sd X F p W (anchors X) (adm X) Z Zs V β ts E)
    (he' : e'.IsRead hG c α 𝔅 B geo Sd X F p W (anchors X) (adm X) Z Zs V' β ts E)
    {u s : Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier) (hs : ∀ x, s x ∈ G.carrier)
    (R : MoveRel (oldSeq S n) u s 𝔅 (B.support X) (geo.boundaryBondsIn Sd (B.support X)) e e')
    (hF : ∀ i, 1 ≤ i → i ≤ j → ∀ μ, ∀ x ∈ B.support X, Ad (s x) (F i μ x) = F i μ x) (hsA : ∀ y ∈ anchors X, s y = 1)
    (hreal : u = 1 ∨ ((∀ μ x, x ∈ blockSet (oldSeq S n) 𝔅 → x + unit _ μ ∈ blockSet (oldSeq S n) 𝔅 → e.A μ x ∈ G.lie) ∧
      (∀ μ x, IsInteriorBond (oldSeq S n) (B.support X : Set (Site (SequenceAverages.N0 (oldSeq S n)))) μ x → e.D μ x ∈ G.lie) ∧
      (∀ x ∈ B.support X, e.r x ∈ G.carrier) ∧ (∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sd (B.support X) (i + 1) → e.h i μ x ∈ G.lie) ∧
      ∀ i μ x, F i μ x ∈ G.lie))
    {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ ν x, H ν x ∈ G.lieC) {t : ℝ} (ht : t < ts) (h1 : FieldBounds S Z n V β t H)
    (h2 : FieldBounds S Zs n V β (t * E) H) (h1' : FieldBounds S Z n V' β t (AdF1 u H)) (h2' : FieldBounds S Zs n V' β (t * E) (AdF1 u H)) :
    e'.fn hG B geo Sd X F p W (AdF1 u H) = e.fn hG B geo Sd X F p W H := by
  have hAd : ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ ν x, H ν x ∈ G.lieC) → ∀ ν x, AdF1 u H ν x ∈ G.lieC := fun hH ν x =>
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (GaugeGroup.carrier_le_lieCStabilizer (hu x)) (hH ν x)
  -- the values at a form with the arguments in the domain
  have key : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → (u = 1 ∨ ∀ ν x, H ν x ∈ G.lie) → ∀ t < ts,
      FieldBounds S Z n V β t H → FieldBounds S Zs n V β (t * E) H → FieldBounds S Z n V' β t (AdF1 u H) → FieldBounds S Zs n V' β (t * E) (AdF1 u H) →
        e'.fn hG B geo Sd X F p W (AdF1 u H) = e.fn hG B geo Sd X F p W H := by
    intro H hH hHr t ht h1 h2 h1' h2'
    obtain ⟨d1, d2, -⟩ := he.dom H hH t ht h1 h2
    obtain ⟨-, d2', k6⟩ := he'.dom _ (hAd hH) t ht h1' h2'
    have e0 : moveForm hG (oldSeq S n) W H = cutForm W H := moveForm_of_mem (S := oldSeq S n) hH
    have d1' : SmallMove G (oldSeq S n) c e.U e.A (moveForm hG (oldSeq S n) W H) α 𝔅 := by rw [e0]; exact d1
    refine BoundaryFamily.apply_eq_of_rel (s := s) hB hX hint hrot hAn d2 d2' hu hs (fun b => R.triple_U hu hH he.support b) (fun b hb => R.triple_J hu hH he.support b hb)
      (fun x hx => R.triple_rotation K hSq hu hH he.support d1' hx)
      (fun i μ x hx => by
        obtain ⟨⟨p₁, p₂, hb⟩, -⟩ := he.field i μ x hx
        exact R.triple_field K hSq hu hH d1' hx (he.bonds i μ x hx) hb) hF hsA ?_
    rcases hreal with hu1 | ⟨k1, k2, k3, k4, k5⟩
    · exact Or.inl hu1
    rcases hHr with hu1 | hHr
    · exact Or.inl hu1
    have hm : ∀ ν x, moveForm hG (oldSeq S n) W H ν x ∈ G.lie := fun ν x => by
      rw [e0]
      unfold cutForm
      split_ifs
      exacts [hHr ν x, G.zero_mem_lie]
    have hexp : ∀ M ∈ G.lie, expU (Complex.I • aC (oldSeq S n) • M) ∈ G.carrier := fun M hM => exp_mem_of_lie G (G.smul_mem_lie hM (a0 (oldSeq S n)))
    have hmem : ∀ ν x, x ∈ B.support X → x + unit _ ν ∈ B.support X →
        moveC (moveC e.U (aC (oldSeq S n) • e.A)) (aC (oldSeq S n) • moveForm hG (oldSeq S n) W H) ν x ∈ G.carrier := fun ν x hx hx' =>
      G.carrier.mul_mem (hexp _ (hm ν x)) (G.carrier.mul_mem (hexp _ (k1 ν x (he.support x hx) (he.support _ hx'))) (d1.gauge ν x))
    refine Or.inr ⟨fun b => hmem _ _ (mem_bondsIn.1 b.2).1 (mem_bondsIn.1 b.2).2, fun b hb => ?_, fun x hx => ?_, fun i μ x hx => ?_, k5, k6⟩
    · -- the current at an interior bond reads the configuration on the support
      set Un := moveC (moveC e.U (aC (oldSeq S n) • e.A)) (aC (oldSeq S n) • moveForm hG (oldSeq S n) W H) with hUn
      have e1 := current_congr_interior (S := oldSeq S n) hG (W := (B.support X : Set (Site (SequenceAverages.N0 (oldSeq S n))))) (U := Un)
        (U' := fun ν x => if x ∈ B.support X ∧ x + unit _ ν ∈ B.support X then Un ν x else 1) (fun ν x hx => (ite_eq_left ⟨hx.1, hx.2⟩).symm) hb
      show CoreLean.current (aC (oldSeq S n)) hG Un b.1.1 b.1.2 + e.D b.1.1 b.1.2 ∈ G.lie
      rw [e1]
      refine hG.add_mem _ (current_mem_lie hG (a0 (oldSeq S n)) (fun ν x => ?_) _ _) _ (k2 _ _ hb)
      split_ifs with hx
      exacts [hmem ν x hx.1 hx.2, G.carrier.one_mem]
    · exact G.carrier.mul_mem (G.carrier.inv_mem (moveGauge_mem_carrier K hSq d1' he.support k1 (fun ν x _ _ => hm ν x) x)) (k3 x hx)
    · obtain ⟨⟨p₁, p₂, hb⟩, -, hh⟩ := he.field i μ x hx
      show (if (μ, x) ∈ geo.boundaryBondsIn Sd (B.support X) (i + 1) then
        fieldTransport (oldSeq S n) e.U e.A (moveForm hG (oldSeq S n) W H) i μ (crd (oldSeq S n) i ((oldSeq S n).ef x)) (e.h i μ x) else e.h i μ x) ∈ G.lie
      rw [ite_eq_left hx]
      exact K.real_field (oldSeq S n) hSq e.U e.A _ α 𝔅 d1' k1 (fun ν x _ _ => hm ν x) i p₁ p₂ μ _ hb _ (k4 i μ x hx) hh
  by_cases hu1 : u = 1
  · exact key H hH (Or.inl hu1) t ht h1 h2 h1' h2'
  let T : Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
    ContinuousLinearMap.pi fun μ => ContinuousLinearMap.pi fun x => (AdL (u x)).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Matrix (Fin N) (Fin N) ℂ) x).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) μ))
  have hT : ∀ H, T (fun ν x => (H ν x)ᴴ) = fun ν x => (T H ν x)ᴴ := fun H => funext fun ν => funext fun x =>
    (SmallFieldDecay.Ad_conjTranspose (G.unitary _ (hu x)) (H ν x)).symm
  have g := ((isGuard_fieldBounds (n := n) hG Z hV β one_pos (ContinuousLinearMap.id ℂ _) fun _ => rfl).and
    (isGuard_fieldBounds (n := n) hG Zs hV β hE (ContinuousLinearMap.id ℂ _) fun _ => rfl)).and
      ((isGuard_fieldBounds (n := n) hG Z hV' β one_pos T hT).and (isGuard_fieldBounds (n := n) hG Zs hV' β hE T hT))
  refine eq_of_real_of_guard (Φ₁ := fun H => e'.fn hG B geo Sd X F p W (AdF1 u H)) (Φ₂ := fun H => e.fn hG B geo Sd X F p W H) hG g (fun H hH t ht hb => ?_)
    (fun H hH t ht hb => ?_) (fun H hH t ht hb => ?_) hH ht ⟨⟨h1.mono_h (mul_one t).ge, h2⟩, h1'.mono_h (mul_one t).ge, h2'⟩
  · exact (boundaryMoveFn_analyticAt_of_fieldBounds (α := α) K hSq hG hle hB hX he'.support F p he'.D_mem he'.r_mem he'.field hE (fun H hH t ht h1 h2 => (he'.dom H hH t ht h1 h2).imp_right And.left) (hAd hH) ht
      (hb.2.1.mono_h (mul_one t).le) hb.2.2).comp_of_eq (T.analyticAt H) rfl
  · exact boundaryMoveFn_analyticAt_of_fieldBounds (α := α) K hSq hG hle hB hX he.support F p he.D_mem he.r_mem he.field hE (fun H hH t ht h1 h2 => (he.dom H hH t ht h1 h2).imp_right And.left) hH ht
      (hb.1.1.mono_h (mul_one t).le) hb.1.2
  · exact key H (fun ν x => GaugeGroup.lie_subset_lieC (hH ν x)) (Or.inr hH) t ht (hb.1.1.mono_h (mul_one t).le) hb.1.2 (hb.2.1.mono_h (mul_one t).le) hb.2.2

end Function

end CoreLean.WilsonLoop

end
