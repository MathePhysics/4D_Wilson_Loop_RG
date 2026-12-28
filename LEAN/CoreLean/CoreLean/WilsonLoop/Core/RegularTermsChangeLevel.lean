module

public import CoreLean.DomainPair2
public import CoreLean.DomainPair4
public import CoreLean.WilsonLoop.Core.LevelRegularFamily

/-!
# Old regular terms at another level of the chain

In Core `def:old-terms`, the family produced at level `i + 1` is used on a sequence
which can have further nonempty domains. Its pair spaces are still those of order
`i + 1`. We compare them on any two sequences with the same lattice and block sizes.

## Main statements

* `DomainSeq.pairSpace₂_eq_of_small` gives equality of the pair spaces for small radii.
* `DomainSeq.exists_regularTerms_of_pairSpace₂_eq` keeps the very same functions on pairs, and
  `Cover.AgreeOnSmallDomains.changeSeq` their agreement on the small domains.
* `ZeroCouplingSetting.exists_pairSpace₂_levelPairSetting_eq` applies the comparison to the levels
  of the chain in Core `thm:small-field-step`, at a radius uniform in the setting, and
  `ZeroCouplingSetting.exists_regularTerms_changeLevel` transfers the families.

## Implementation notes

The minimal sequence of a union of cubes is independent of the ambient domains.
But `derivedMinimiserOn` makes a choice in a type indexed by the ambient sequence.
Use Core `lem:layer-pair`(i),(v) on the full torus up to each order to compare the two
choices on the bonds of the union. This gives the same bounds on its twice shrunken
interior. The smallness constant is chosen before the torus, order and block size.
It is the first witness of `layerPair_ItoV_R`, definitionally `RetainedUnit.LAc.cdl`.
We read it directly from that theorem to avoid importing the localised action.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:pair-space`,
  `def:regular-terms`, `def:old-terms`, `lem:layer-pair`, `thm:small-field-step`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedSmallField RetainedVariational RetainedGauge MultiscaleAverages WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

namespace DomainSeq

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
  {P : DerivedConstants hG S.L} {A : PairSettingNumbers P}
  {hM : A.blockThreshold ≤ S.L ^ e} {D D' : DomainSeq S e he R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "T" => D.toSeqDom
local notation "T'" => D'.toSeqDom
local notation "Q" => A.toPairSetting T hM
local notation "Q'" => A.toPairSetting T' hM

omit [NeZero N] in
/-- The witnesses of Core `def:local-divergence-form` read only the lattice and the set
of bonds. In particular one can keep all three forms. -/
theorem isOfSize_changeSeq (D' : DomainSeq S e he R) {βd γ : ℝ}
    {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 T)}
    {i : ℕ} {J : Form1 N (SequenceAverages.N0 T)} (h : IsOfSize T hG βd X U i γ J) :
    IsOfSize D'.toSeqDom hG βd X U i γ J := by
  obtain ⟨hγ, K, ψ, p, hw⟩ := h
  refine ⟨hγ, K, ψ, p, ?_⟩
  cases hw
  constructor <;> assumption

/-- Condition (iv) of Core `def:pair-space` transfers if both derived configurations agree
on the bonds of each union of cubes. Their defining hypotheses already agree, since both
minimal sequences are formed from the lattice and the same union of cubes. -/
theorem derivedBounds_changeSeq (D' : DomainSeq S e he R) {j : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {α₀ : ℝ} {U V : Config N (SequenceAverages.N0 T)}
    (h : DerivedBounds T P A.mc (Q).mc_le (Q).m₁_le j X α₀ U V)
    (heq : ∀ m (_ : m + 1 ≤ j) (hk : m + 1 ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))),
      Z ⊆ X → IsCubeUnion T (gridSide T (S.L ^ e) m) Z →
      ∀ W, W = V ∨ W = U → ∀ μ x, x ∈ bondsOf (fineSet T Z) μ →
        derivedMinimiser D'.toSeqDom hG P A.mc (m + 1) hk (Q).mc_le (Q).m₁_le Z U W μ x =
          derivedMinimiser T hG P A.mc (m + 1) hk (Q).mc_le (Q).m₁_le Z U W μ x) :
    DerivedBounds D'.toSeqDom P A.mc (Q).mc_le (Q).m₁_le j X α₀ U V := by
  rintro (_ | m) hm hmj hk Z hZX hZ
  · omega
  obtain ⟨hV, hU, hb⟩ := h (m + 1) hm hmj hk Z hZX hZ
  refine ⟨hV, hU, fun W' hW' => ?_⟩
  obtain ⟨W, hW, rfl⟩ : ∃ W, (W = V ∨ W = U) ∧
      W' = derivedMinimiser D'.toSeqDom hG P A.mc (m + 1) hk (Q).mc_le (Q).m₁_le Z U W := by
    rcases hW' with h' | h'
    · exact ⟨V, Or.inl rfl, h'⟩
    · exact ⟨U, Or.inr rfl, h'⟩
  have hw := heq m hmj hk Z hZX hZ W hW
  have hw₀ := hb (derivedMinimiser T hG P A.mc (m + 1) hk (Q).mc_le (Q).m₁_le Z U W)
    (hW.imp (congrArg _) (congrArg _))
  have hmM : 1 ≤ e := (Nat.zero_le _).trans_lt (A.mc_lt_of_blockThreshold_le hM)
  have hmk : m ≤ S.k := Nat.le_of_succ_le hk
  constructor
  · intro μ ν x hμν hx
    have hs := gridSide_pos T e m
    have hpos : 0 < 2 * S.L ^ (S.mT + S.k - (e + m)) := by
      have hL : 0 < S.L := (T).Lpos
      positivity
    have hp := ellT_eq_gridSide T (m := e) (j := m) (Nat.add_le_add he hmk)
    have hsub : fineSet T (tildeNeg T (gridSide T (S.L ^ e) m) 2 Z) ⊆ fineSet T Z :=
      fun _ hy => tildeNeg_subset T hs hpos hp Z (tilde_tildeNeg_two T hs hpos hp Z (Or.inl hy))
    have hνμ := hsub hx.2.2.2
    rw [add_right_comm] at hνμ
    rw [SmallPlaquettes.plaq_congr _ _ μ ν x (hw μ x ⟨hsub hx.1, hsub hx.2.1⟩)
      (hw ν _ ⟨hsub hx.2.1, hsub hx.2.2.2⟩) (hw μ _ ⟨hsub hx.2.2.1, hνμ⟩)
      (hw ν x ⟨hsub hx.1, hsub hx.2.2.1⟩)]
    exact hw₀.1 μ ν x hμν hx
  · intro μ x hx
    have hint := interior_of_tildeNeg_two T hmk hmM Z μ x hx
    rw [SupportCont.current_local (aC D'.toSeqDom) hG _ _ μ x (six_of_interior hw hint)]
    exact hw₀.2 μ x hx

variable (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
  (h28 : 28 ≤ S.L) (hP : P.Good) (hϱ : P.ϱ ≤ A.layer.ϱb) (h27 : 27 ≤ R)
  {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
  (hsmall : (S.L : ℝ) ^ e * (α₀ + α₁) ≤
    Classical.choose (layerPair_ItoV_R G hG hGc hconn
      (refSeqDom S.L S.odd_L S.three_le_L) h28 P hP))

include hϱ h27 hα₀ hα₁ hsmall in
/-- Both choices of the derived minimiser in Core `def:pair-space`(iv) give the same
configuration on the bonds of the union `Z`. Apply Core `lem:layer-pair`(i),(v) at the
order of the union, with the representative at the original order, or with zero form for
the real configuration. -/
theorem derivedMinimiser_changeSeq_of_small (D' : DomainSeq S e he R)
    {i : ℕ} (hi : i + 1 ≤ S.k) {X : Set (Tor (ellT S.L S.mT))}
    {q : RetainedSmallField.PairOn (N := N) T X} {U : SupportedConfig T (fineSet T X) N}
    {B : XBonds T X → Mat} {γ : ℝ} (hq : PairSpaceRep Q (i + 1) X α₀ α₁ γ q U B)
    {m : ℕ} (hmi : m + 1 ≤ i + 1) {Z : Set (Tor (ellT S.L S.mT))} (hZX : Z ⊆ X)
    (hZ : IsCubeUnion T (gridSide T (S.L ^ e) m) Z)
    (W : Config N (SequenceAverages.N0 T))
    (hW : W = pairConfig T q ∨ W = supportedConfigValue T (fineSet T X) U) :
    ∀ μ x, x ∈ bondsOf (fineSet T Z) μ →
      derivedMinimiser D'.toSeqDom hG P A.mc (m + 1) (hmi.trans hi) (Q).mc_le (Q).m₁_le Z
        (supportedConfigValue T (fineSet T X) U) W μ x =
      derivedMinimiser T hG P A.mc (m + 1) (hmi.trans hi) (Q).mc_le (Q).m₁_le Z
        (supportedConfigValue T (fineSet T X) U) W μ x := by
  classical
  have hm := hmi.trans hi
  have hmc := (A.mc_lt_of_blockThreshold_le hM).le
  have hsize := A.two_mul_pow_mc_le_blockThreshold.trans hM
  let Y := localisedSeq (univSeq T m hm) P.m₁ A.mc (m + 1) Z hm hmc h27
  let F := retainedBaseReblock Y P.m₁ (Q).m₁_le (retained_base_cells (S := Y) (Q).m₁_le)
  let Zf := SeqDom.ef F ⁻¹' Z
  let U₀ := supportedConfigValue T (fineSet T X) U
  let UZ := restrictSupport F Zf U₀
  let VZ := restrictSupport F Zf W
  -- The bounds of the representative hold at every order up to i + 1.
  obtain ⟨hU, hB, hpl, hb, heq⟩ := rep_layer_hyps T Q i hi hmc h27 hZX hα₀.le hq
  have hΩ (l : ℕ) (hl : l ≤ m + 1) :
      (univSeq T m hm).Ω l = (univSeq T i hi).Ω l := by
    simp only [univSeq, ite_eq_left hl, ite_eq_left (hl.trans hmi)]
  have hpl' : ∀ l ≤ m + 1, ∀ μ ν x, μ ≠ ν →
      PlaqIn (SeqDom.ef F ⁻¹' (Z ∩ (univSeq T m hm).Ω l)) μ ν x →
      hs ((plaq (supportedConfigValue F Zf UZ) μ ν x : Mat) - 1) ≤
        α₀ * (a0 T / sp S.L S.k l) ^ 2 := by
    intro l hl
    rw [hΩ l hl]
    exact hpl l (hl.trans hmi)
  obtain ⟨B', hB', hV, hb'⟩ : ∃ B' : supportBondSet F Zf → Mat,
      (∀ b, B' b ∈ G.lieC) ∧ VZ = supportMove UZ B' ∧
      ∀ l ≤ m + 1, ∀ b : supportBondSet F Zf,
        b.val ∈ supportBondSet F (SeqDom.ef F ⁻¹' (Z ∩ (univSeq T m hm).Ω l)) →
        sp S.L S.k l * ‖B' b‖ ≤ α₁ := by
    rcases hW with rfl | rfl
    · refine ⟨fun b => formValue T X B b.val.1 b.val.2, hB, funext fun b => (heq b).symm, ?_⟩
      intro l hl
      rw [hΩ l hl]
      exact hb l (hl.trans hmi)
    · refine ⟨fun _ => 0, fun _ => G.lie_subset_lieC G.zero_mem_lie, (supportMove_zero UZ).symm,
        fun _ _ _ _ => ?_⟩
      simpa using hα₁.le
  -- Localise the full torus to Z. The two localised sequences are definitionally equal.
  obtain ⟨_, _, hLP⟩ := (layerPair_ItoV_R G hG hGc hconn
    (refSeqDom S.L S.odd_L S.three_le_L) h28 P hP).choose_spec.choose_spec
  have htop : (univSeq T m hm).Ω (m + 2) = ∅ := ite_eq_right (by omega)
  obtain ⟨⟨hne, _⟩, _, _, _, hv⟩ := hLP (univSeq T m hm) m ((Q).toUniv m hm)
    rfl (.refl _) hϱ hm htop h27 hmc hsize Z hZ Z (layerSupport_self (univSeq T m hm) Z) α₀ α₁
    hα₀ hα₁ hsmall UZ VZ B' hU hB' hV hpl' hb'
  obtain ⟨d, hd⟩ := derivedMinimiser_localised T Q m hm hmc h27 Z U₀ W hne
  obtain ⟨d', hd'⟩ := derivedMinimiser_localised D'.toSeqDom (A.toPairSetting D'.toSeqDom hM)
    m hm hmc h27 Z U₀ W hne
  obtain ⟨hcrit, _⟩ := hv UZ B' hU hB' hV hpl' hb' d d'
  intro μ x hx
  refine (congrFun (congrFun hd' μ) x).trans (Eq.trans ?_ (congrFun (congrFun hd μ) x).symm)
  -- The relative gauge of (v) cancels against the two gauges of the derived fields.
  have cancel (a b c f u v : Matˣ) (h : v = c⁻¹ * a * u * (f⁻¹ * b)⁻¹) :
      c * v * f⁻¹ = a * u * b⁻¹ := by rw [h]; group
  let y := x + unit (SequenceAverages.N0 T) μ
  exact cancel (d.wB x) (d.wB y) (d'.wB x) (d'.wB y)
    (d.critical μ x) (d'.critical μ x) (hcrit ⟨(μ, x), hx⟩)

include hϱ h27 hα₀ hα₁ hsmall in
/-- A representative of Core `def:pair-space` remains a representative after a change
of the ambient domains. The constants of the pair setting are kept fixed. -/
theorem pairSpaceRep_changeSeq_of_small (D' : DomainSeq S e he R)
    {i : ℕ} (hi : i + 1 ≤ S.k) {X : Set (Tor (ellT S.L S.mT))}
    {q : RetainedSmallField.PairOn (N := N) T X} {U : SupportedConfig T (fineSet T X) N}
    {B : XBonds T X → Mat} {γ : ℝ} (hq : PairSpaceRep Q (i + 1) X α₀ α₁ γ q U B) :
    PairSpaceRep (A.toPairSetting D'.toSeqDom hM) (i + 1) X α₀ α₁ γ q U B := by
  refine { hq with
    second_size := isOfSize_changeSeq (D := D) D' hq.second_size
    derived := derivedBounds_changeSeq (D := D) (A := A) (hM := hM) D' hq.derived ?_ }
  intro m hmi _ Z hZX hZ
  exact derivedMinimiser_changeSeq_of_small hGc hconn h28 hP hϱ h27 hα₀ hα₁ hsmall D' hi hq
    hmi hZX hZ

include hϱ h27 hα₀ hα₁ hsmall in
/-- **Equality of the pair spaces of an old term**, Core `def:pair-space` and
`def:old-terms`. The common scales, block size, separation, pair setting numbers and
smallness condition of Core `lem:layer-pair` suffice. In particular this applies to
two sequences agreeing through the order of the term, whatever the later domains. -/
theorem pairSpace₂_eq_of_small (D D' : DomainSeq S e he R) {i : ℕ} (hi : i + 1 ≤ S.k)
    (X : Set (Tor (ellT S.L S.mT))) :
    pairSpace₂ (A.toPairSetting D.toSeqDom hM) (i + 1) X α₀ α₁ =
      pairSpace₂ (A.toPairSetting D'.toSeqDom hM) (i + 1) X α₀ α₁ := by
  ext q
  constructor
  · rintro ⟨U, B, hq⟩
    exact ⟨U, B, pairSpaceRep_changeSeq_of_small hGc hconn h28 hP hϱ h27 hα₀ hα₁ hsmall D' hi hq⟩
  · rintro ⟨U, B, hq⟩
    exact ⟨U, B, pairSpaceRep_changeSeq_of_small (D := D') hGc hconn h28 hP hϱ h27 hα₀ hα₁
      hsmall D hi hq⟩

/-- Transfer all clauses of Core `def:regular-terms` once the pair spaces are identified.
The isometry of the full torus has the same permutation and translation vector, and
the minimal field in clause (iv) is on the same full sequence. The term family is
unchanged even at arguments outside the pair spaces. -/
theorem exists_regularTerms_of_pairSpace₂_eq {j : ℕ} {E₀ κ : ℝ}
    (h : ∀ X, pairSpace₂ Q j X α₀ α₁ = pairSpace₂ Q' j X α₀ α₁)
    (t : RegularTerms Q j α₀ α₁ E₀ κ) :
    ∃ t' : RegularTerms Q' j α₀ α₁ E₀ κ, t'.E = t.E := by
  refine ⟨{
    E := t.E
    holo := ?_
    gauge_inv := ?_
    bound := ?_
    sum_covariant := ?_
    grid_covariant := ?_
    perm_covariant := ?_
    interior_local := ?_
  }, rfl⟩
  · simpa only [h] using! t.holo
  · simpa only [h] using! t.gauge_inv
  · simpa only [h] using! t.bound
  · intro hj
    obtain ⟨ε, hε, hs⟩ := t.sum_covariant hj
    refine ⟨ε, hε, fun r => ?_⟩
    simpa only [h] using! hs ⟨r.P, r.t, r.t_mem⟩
  · simpa only [h] using! t.grid_covariant
  · simpa only [h] using! t.perm_covariant
  · simpa only [h] using! t.interior_local

/-- **The agreement on the small domains does not depend on the ambient domains** either, Core
`eq:small-domain-agreement`, once the pair spaces are identified on the torus and on its cover. The
domains and the covering map read the lattices and the order only. -/
theorem _root_.CoreLean.Cover.AgreeOnSmallDomains.changeSeq {S' : Scales} {he' : e ≤ S'.mT}
    {D₁ D₂ : DomainSeq S e he R} {D₁' D₂' : DomainSeq S' e he' R} {d j : ℕ}
    {hc₁ : Cover.IsCover D₁.toSeqDom D₁'.toSeqDom d} {Q₁ : PairSetting hG D₁.toSeqDom}
    {Q₂ : PairSetting hG D₂.toSeqDom} {Q₁' : PairSetting hG D₁'.toSeqDom}
    {Q₂' : PairSetting hG D₂'.toSeqDom} {E : TermFamily (N := N) D₁.toSeqDom}
    {E' : TermFamily (N := N) D₁'.toSeqDom} {α₀ α₁ : ℝ}
    (h : Cover.AgreeOnSmallDomains hc₁ Q₁ Q₁' j α₀ α₁ E E')
    (hc₂ : Cover.IsCover D₂.toSeqDom D₂'.toSeqDom d)
    (hQ : ∀ X, pairSpace₂ Q₁ j X α₀ α₁ = pairSpace₂ Q₂ j X α₀ α₁)
    (hQ' : ∀ X, pairSpace₂ Q₁' j X α₀ α₁ = pairSpace₂ Q₂' j X α₀ α₁) :
    Cover.AgreeOnSmallDomains hc₂ Q₂ Q₂' j α₀ α₁ E E' := fun X' hX' hs ↦
  ⟨(h X' hX' hs).1, fun z' hz' q hq hq' ↦
    (h X' hX' hs).2 z' hz' q ((hQ _).symm ▸ hq) ((hQ' _).symm ▸ hq')⟩

end DomainSeq

namespace ZeroCouplingSetting

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (K : RegularFamilyNumbers G L)
  (hM : K.A.blockThreshold ≤ L ^ P.e) {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
  (hsmall : (L : ℝ) ^ P.e * (α₀ + α₁) ≤
    Classical.choose (layerPair_ItoV_R G G.lieInput_of_compactSpace G.isClosed_mats
      G.isConnected_carrier
      (refSeqDom L P.odd_L P.three_le_L) (le_trans (by decide : 28 ≤ 49) P.fortyNine_le_L)
      K.P₀ K.isAdmissible.good))

include hα₀ hα₁ hsmall in
/-- **The pair space of order `i + 1` on the torus of the chain**, Core `def:pair-space`
and `def:old-terms`. The levels use the same numbers `K.A`, in particular the same
derived constants, `m_c`, `β_d` and `B_r`. The order of the new level can be arbitrary. -/
theorem pairSpace₂_levelPairSetting_eq_of_small {n m i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (X : Set (Tor (ellT L (P.e + m + 1)))) :
    pairSpace₂ (P.levelPairSetting K.A hM n m i hi) (i + 1) X α₀ α₁ =
      pairSpace₂ (P.levelPairSetting K.A hM n m j hj) (i + 1) X α₀ α₁ :=
  DomainSeq.pairSpace₂_eq_of_small (S := P.chainScales n m) (e := P.e) (R := P.R)
    (hG := G.lieInput_of_compactSpace) (P := K.P₀) (A := K.A) (hM := hM)
    (i := i) G.isClosed_mats G.isConnected_carrier
    (le_trans (by decide : 28 ≤ 49) P.fortyNine_le_L) K.isAdmissible.good K.isAdmissible.ϱ_le
    P.twentySeven_le_R hα₀ hα₁ hsmall (P.levelTorus n m i hi) (P.levelTorus n m j hj)
    (Nat.succ_le_succ hi) X

/-- **A uniform radius at which the pair spaces of an order do not depend on the level**, Core
`def:pair-space` and `def:old-terms` in `thm:small-field-step`. For each choice of the numbers `K`,
the bound on `M (α₀ + α₁)` is positive and independent of the setting in the regime, of the torus
and of both levels. -/
theorem exists_pairSpace₂_levelPairSetting_eq (hL : Odd L) (h28 : 28 ≤ L) :
    ∃ c > (0 : ℝ), ∀ (P : ZeroCouplingSetting G L) (hM : K.A.blockThreshold ≤ L ^ P.e),
      ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (L : ℝ) ^ P.e * (α₀ + α₁) ≤ c →
      ∀ (n m i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (X : Set (Tor (ellT L (P.e + m + 1)))),
        pairSpace₂ (P.levelPairSetting K.A hM n m i hi) (i + 1) X α₀ α₁ =
          pairSpace₂ (P.levelPairSetting K.A hM n m j hj) (i + 1) X α₀ α₁ := by
  have h3 : 3 ≤ L := le_trans (by decide : 3 ≤ 28) h28
  have hc := (layerPair_ItoV_R G G.lieInput_of_compactSpace G.isClosed_mats
    G.isConnected_carrier (refSeqDom L hL h3) h28 K.P₀
    K.isAdmissible.good).choose_spec.choose_spec.1
  exact ⟨_, hc, fun P hM α₀ α₁ hα₀ hα₁ hsmall n m i j hi hj X ↦
    P.pairSpace₂_levelPairSetting_eq_of_small K hM hα₀ hα₁ hsmall hi hj X⟩

/-- **A uniform radius for changing the level of an old family**, Core `def:old-terms`
in `thm:small-field-step` (`exists_pairSpace₂_levelPairSetting_eq`). At such radii, the family is
unchanged on all pairs. -/
theorem exists_regularTerms_changeLevel (hL : Odd L) (h28 : 28 ≤ L) :
    ∃ c > (0 : ℝ), ∀ (P : ZeroCouplingSetting G L) (hM : K.A.blockThreshold ≤ L ^ P.e),
      ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (L : ℝ) ^ P.e * (α₀ + α₁) ≤ c →
      ∀ (n m i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) (E₀ κ : ℝ)
        (t : RegularTerms (P.levelPairSetting K.A hM n m i (hij.trans hj)) (i + 1) α₀ α₁ E₀ κ),
        ∃ t' : RegularTerms (P.levelPairSetting K.A hM n m j hj) (i + 1) α₀ α₁ E₀ κ,
          t'.E = t.E := by
  obtain ⟨c, hc, h⟩ := exists_pairSpace₂_levelPairSetting_eq (G := G) K hL h28
  exact ⟨c, hc, fun P hM α₀ α₁ hα₀ hα₁ hsmall n m i j hij hj E₀ κ t ↦
    DomainSeq.exists_regularTerms_of_pairSpace₂_eq (S := P.chainScales n m) (e := P.e) (R := P.R)
      (hG := G.lieInput_of_compactSpace) (P := K.P₀) (D := P.levelTorus n m i (hij.trans hj))
      (D' := P.levelTorus n m j hj) (A := K.A) (hM := hM) (j := i + 1)
      (h P hM α₀ α₁ hα₀ hα₁ hsmall n m i j (hij.trans hj) hj) t⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
