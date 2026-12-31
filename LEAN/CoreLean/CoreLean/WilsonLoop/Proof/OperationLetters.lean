module

public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.TermPieceChain
public import CoreLean.WilsonLoop.Lattice.ComplexTransport
public import CoreLean.WilsonLoop.Proof.GroupSum

/-!
# Letters before the operation and their pieces

## Main definitions

* `DressedLoopForm.Letter` indexes the letters by their value space. The traversal retains
  the order and orientations of the bonds. An insertion retains the outer variables.
* `Letter.cubes` and `Letter.readingSet` are sets on the current grid, even for old insertions.
* `Label.letterDomains` gives the domains of a letter before choosing a chain.
* `Letter.piece` uses the Core coefficient except at the empty triple away from all components.

## Main statements

* `Letter.dependenceSet_subset_cubes` gives the insertion's coverage on the current grid.
* `Letter.sum_piece` sums the three expansions at compatible readings.

## Implementation notes

The form belongs to the term just before the operation of its own order. We keep the
representative of the complex field. Readings on the domains of a chain are supplied with
the endpoint actions and outer transport already performed.

## References

* Supplement `def:letters`, `lem:letter-pieces`, `def:letter-parts`.
* [WL] `def:dressed-loop`, `sec:large-field-step`.
* Core `def:term-pieces`, `def:left-behind`(K1).
-/

@[expose] public section

open Finset PiTensorProduct Metric

open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

section Traversals

variable {n : ℕ} {κ : Type*} (γ : κ → List (Bond n)) (s : ℕ) (m : κ × ℕ)

/-- The ordered fine bonds of traversal `m` (Supplement `def:letters`(i)). The last block can
be short for a general list. -/
def traversalBonds : List (Bond n) :=
  ((γ m.1).drop (m.2 * s)).take s

theorem length_traversalBonds_le : (traversalBonds γ s m).length ≤ s := by
  exact List.length_take_le _ _

/-- The positions are exactly those used by `loopTraversals` and `traversalSites`
(Supplement `def:letters`(i)). -/
theorem mem_traversalBonds (hs : 0 < s) {b : Bond n} :
    b ∈ traversalBonds γ s m ↔ ∃ p : Fin (γ m.1).length, p.val / s = m.2 ∧ (γ m.1).get p = b := by
  rw [traversalBonds, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_take, List.length_drop] at hi
    refine ⟨⟨m.2 * s + i, by omega⟩, (Nat.div_eq_iff hs).2 ?_, ?_⟩
    · dsimp
      omega
    · rw [List.getElem_take, List.getElem_drop]
      rfl
  · rintro ⟨p, hp, rfl⟩
    rw [Nat.div_eq_iff hs] at hp
    refine ⟨p.val - m.2 * s, by rw [List.length_take, List.length_drop]; omega, ?_⟩
    rw [List.getElem_take, List.getElem_drop, List.get_eq_getElem]
    congr 1
    omega

end Traversals

open Label.TermPieceChain

/-- The domains of Supplement `def:letters`(iii) for reading set `D`, without choosing the
fields of a chain. The first domain is the finer enlargement of `D_*` (Core `def:term-pieces`).
At order zero we use the order-zero grid for this enlargement. -/
def Label.letterDomains {C : CubeSystem} {k : ℕ} (ℓ : Label C k)
    (𝒳 : Finset (Finset (C.pi k ℓ.ord_le).Idx)) (D : Finset (C.pi k ℓ.ord_le).Idx)
    (σ : Fin 3 → Finset (C.pi k ℓ.ord_le).Idx) : ℓ.ChainDomains :=
  let Y := Cubes.pieceDomain (fun X : 𝒳 ↦ X.val) D (pieceTriple (σ 0) (σ 1) (σ 2))
  { Y₁ := (C.pi (k - 1) ((k.sub_le 1).trans ℓ.ord_le)).enlargeSites 1
      ((C.pi k ℓ.ord_le).unionSites (Y 0))
    Y₂ := Y 1
    Y₃ := Y 2
    Y := Y 3 }

/-- The domains of Supplement `def:letters`(iii) agree with the final stage of a term chain
with the same reading set exactly when the first domains agree. Core `def:term-pieces`
prescribes the finer enlargement, while the chain carries `Y₁` as data. -/
theorem Label.letterDomains_eq_pieceStages_iff {N k : ℕ} [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] {C : CubeSystem} {ℓ : Label C k} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi k ℓ.ord_le).Idx)} (A : ℓ.TermPieceChain G P 𝒳)
    (σ : Fin 3 → Finset (C.pi k ℓ.ord_le).Idx) :
    ℓ.letterDomains 𝒳 A.D σ = A.pieceStages (pieceTriple (σ 0) (σ 1) (σ 2)) 3 ↔
      (ℓ.letterDomains 𝒳 A.D σ).Y₁ = A.Y₁ := by
  constructor
  · exact fun h ↦ congrArg Label.ChainDomains.Y₁ h
  · exact fun h ↦ congrArg (fun Y₁ ↦ ({ ℓ.letterDomains 𝒳 A.D σ with Y₁ } : ℓ.ChainDomains)) h

namespace DressedLoopForm

variable {N k : ℕ} {C : CubeSystem} {G : GaugeGroup N} {t : CoreTerm C G k}
  {κ : Type} [DecidableEq κ] [Fintype κ] {d : κ → ℕ} {γ : κ → List (Bond C.size)}

/-- Letters of the term before the operation, indexed by their matrix or interval tensor space
(Supplement `def:letters`(i), [WL] `def:dressed-loop`). -/
inductive Letter (F : DressedLoopForm t γ (d := d)) : Type → Type 1
  /-- A traversal of a loop at this step. -/
  | traversal (m : κ × ℕ) (hm : m ∈ loopTraversals γ (C.L ^ k)) :
      Letter F (Matrix (Fin (d m.1)) (Fin (d m.1)) ℂ)
  /-- An insertion present in the input form. -/
  | insertion (W : TermGroup C γ t.label.ord_le) (hW : W ∈ F.groups) :
      Letter F (⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)

namespace Letter

variable {F : DressedLoopForm t γ (d := d)} {E : Type} (L : F.Letter E)
  {m : κ × ℕ} (hm : m ∈ loopTraversals γ (C.L ^ k))
  {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.groups)

section Values

variable (π : ∀ c, UnitaryRep G (d c)) (hG : G.LieInput) (V : GField G C.size)
  (B J : Form1 N C.size) (o : ∀ j, Form1 N (C.cellNum j))

/-- A letter at the represented pair `(exp(iB)V, J)` and the supplied outer variables
(Supplement `def:letters`(i)). To descend to pairs one still needs agreement of the represented
bond transports for different presentations of the same first entry on the traversal. -/
def eval : E :=
  match L with
  | traversal m _ => (π m.1).transportC hG V [B] (traversalBonds γ (C.L ^ k) m)
  | insertion W _ =>
    F.insertion W (PairOn.ofConfig _ (AverageHolo.moveC V.toConfig B) J) o

@[simp]
theorem eval_traversal :
    (traversal (F := F) m hm).eval π hG V B J o =
      (π m.1).transportC hG V [B] (traversalBonds γ (C.L ^ k) m) := rfl

@[simp]
theorem eval_insertion :
    (insertion W hW).eval π hG V B J o =
      F.insertion W (PairOn.ofConfig _ (AverageHolo.moveC V.toConfig B) J) o := rfl

/-- To read a traversal on a pair (Supplement `def:letters`(i)), it suffices to identify
the represented transports on its oriented bonds with a function `T` of the corresponding
first entries. This identification is separate from the choice of a presentation. -/
theorem eval_traversal_eq_prod {X : Finset (Site C.size)} (q : PairOn N X)
    (T : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin (d m.1)) (Fin (d m.1)) ℂ)
    (hT : ∀ b ∈ traversalBonds γ (C.L ^ k) m,
      (π m.1).bondTransportC hG V [B] b = T (q.toConfig.val b)) :
    (traversal (F := F) m hm).eval π hG V B J o =
      ((traversalBonds γ (C.L ^ k) m).map fun b ↦ T (q.toConfig.val b)).prod := by
  rw [eval_traversal, UnitaryRep.transportC]
  exact congrArg List.prod (List.map_congr_left hT)

/-- The bound in Supplement `def:letters`(i) with `c'π = 2 cπ`, for one move controlled on
the traversal. No assumption on the free step space is used. -/
theorem norm_eval_traversal_le {r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ b ∈ traversalBonds γ (C.L ^ k) m, B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (hb : ∀ b ∈ traversalBonds γ (C.L ^ k) m, ‖B b.posCoord.1 b.posCoord.2‖ ≤ r / C.L ^ k) :
    ‖(traversal (F := F) m hm).eval π hG V B J o‖ ≤ Real.exp (2 * (π m.1).repConst * r) := by
  rw [eval_traversal]
  refine ((π m.1).norm_transportC_le_of_forall_le hG V (a := r / C.L ^ k)
    (by simpa using hB) (by simpa using hb)).trans (Real.exp_le_exp.2 ?_)
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (π m.1).repConst_nonneg)
  calc
    _ ≤ r / C.L ^ k * C.L ^ k := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast length_traversalBonds_le γ (C.L ^ k) m
    _ = r := div_mul_cancel₀ _ (by positivity)

/-- The letter at the old background with the current and outer variables of the term
(Supplement `lem:letter-pieces`(i)). -/
def atBackground (a : ℂ) (x : t.Field) : E :=
  L.eval π hG (t.backgroundField x) 0 (current a hG (t.backgroundConfig x)) (t.outerVariables x)

@[simp]
theorem atBackground_traversal (a : ℂ) (x : t.Field) :
    (traversal (F := F) m hm).atBackground π hG a x =
      (π m.1 ((t.backgroundField x).hol (traversalBonds γ (C.L ^ k) m)) :
        Matrix (Fin (d m.1)) (Fin (d m.1)) ℂ) := by
  rw [atBackground, eval_traversal, UnitaryRep.transportC_singleton _ _ _ (B := 0)
    (fun _ _ ↦ G.zero_mem_lie), GField.move_zero]

@[simp]
theorem atBackground_insertion (a : ℂ) (x : t.Field) :
    (insertion W hW).atBackground π hG a x = F.insertionAt a hG x W := by
  rw [atBackground, eval_insertion, AverageHolo.moveC_zero]
  rfl

end Values

/-! ### The set and the reading set -/

local notation "g" => C.pi k t.label.ord_le

open Classical in
/-- `X` of Supplement `def:letters`(i). For a group made at an earlier step we first take
the parents of its cubes, then add one layer on the current grid. -/
def cubes : Finset (g).Idx :=
  match L with
  | traversal m _ => (traversalBonds γ (C.L ^ k) m).toFinset.biUnion (g).bondCubes
  | insertion W _ => Cubes.enlarge (CubeGrid.cover (C.groupGrid t.label.ord_le W.1) g W.2.domain)

/-- `X♮` of Supplement `def:letters`(i), one more layer on `π_k`. -/
def readingSet : Finset (g).Idx := Cubes.enlarge L.cubes

theorem mem_readingSet {Q : (g).Idx} :
    Q ∈ L.readingSet ↔ ∃ P ∈ L.cubes, Cubes.Touch P Q := by
  exact Cubes.mem_enlarge

theorem cubes_subset_readingSet : L.cubes ⊆ L.readingSet := by
  exact Cubes.subset_enlarge _

theorem mem_cubes_traversal {Q : (g).Idx} :
    Q ∈ (traversal (F := F) m hm).cubes ↔
      ∃ b ∈ traversalBonds γ (C.L ^ k) m, Q ∈ (g).bondCubes b := by
  simp [cubes]

/-- Both ends of each oriented bond lie in the traversal set (Supplement `def:letters`(i)). -/
theorem ends_subset_cubes_traversal {b : Bond C.size} (hb : b ∈ traversalBonds γ (C.L ^ k) m) :
    {b.site, b.plus} ⊆ (g).unionSites (traversal (F := F) m hm).cubes := by
  refine insert_subset_iff.2 ⟨?_, singleton_subset_iff.2 ?_⟩ <;>
    refine CubeGrid.mem_unionSites.2 ((mem_cubes_traversal hm).2 ⟨b, hb, ?_⟩)
  exacts [CubeGrid.cubeOf_site_mem_bondCubes _, CubeGrid.cubeOf_plus_mem_bondCubes _]

theorem mem_cubes_insertion {Q : (g).Idx} :
    Q ∈ (insertion W hW).cubes ↔ ∃ P ∈ W.2.domain,
      Cubes.Touch (CubeGrid.parent (C.groupGrid t.label.ord_le W.1) g P) Q := by
  simp [cubes, Cubes.mem_enlarge, CubeGrid.cover]

/-- The extra layer covers the dependence set, even on changing grids
(Supplement `def:letters`(i), [WL] `def:dressed-loop`(iii)). -/
theorem dependenceSet_subset_cubes (hside : 8 * C.M ≤ (g).side) :
    W.2.dependenceSet (8 * C.M) ⊆ (g).unionSites (insertion W hW).cubes := by
  have hdvd := C.pi_side_dvd_pi_of_le (j := W.1.val + 1) W.1.isLt t.label.ord_le
  have hcov := CubeGrid.unionSites_subset_cover hdvd W.2.domain
  refine (siteNbhd_mono hcov (hside.trans (Nat.mul_one _).symm.le)).trans ?_
  rw [cubes, ← Cubes.enlargeIter_one, ← CubeGrid.enlargeSites_unionSites]
  exact (g).siteNbhd_subset_enlargeSites 1 _

/-- Both ends of each bond in an interval are covered (Supplement `def:letters`(i)). -/
theorem ends_subset_cubes_insertion (hside : 8 * C.M ≤ (g).side)
    {p : Σ c, Fin (γ c).length} (hp : p ∈ W.2.places) :
    {((γ p.1).get p.2).site, ((γ p.1).get p.2).plus} ⊆
      (g).unionSites (insertion W hW).cubes := by
  exact (W.2.ends_subset_dependenceSet hp _).trans (dependenceSet_subset_cubes hW hside)

/-- The extra coverage required in Supplement `def:letters`(i). The fine sites of the ends of
the outer bonds and the anchors actually used must be supplied by the construction. -/
def CoversOuter (outerEnds anchors : Finset (Site C.size)) : Prop :=
  outerEnds ∪ anchors ⊆ (g).unionSites L.cubes

theorem CoversOuter.subset_readingSet {outerEnds anchors : Finset (Site C.size)}
    (h : L.CoversOuter outerEnds anchors) :
    outerEnds ∪ anchors ⊆ (g).unionSites L.readingSet := by
  exact Subset.trans h (CubeGrid.unionSites_mono L.cubes_subset_readingSet)

/-! ### The three expansions and the K1 exception -/

open ParamExp

variable (𝒳 : Finset (Finset (C.pi k t.label.ord_le).Idx))
  (Φ : t.label.ChainDomains → t.label.ChainParameters → E) (a : E)

local notation "ι" => CubeGrid.Idx (C.pi k t.label.ord_le)
local notation "I₀" => Cubes.innerCubes (fun X : 𝒳 ↦ Subtype.val X)

/-- The final domain `Y(σ)` of Supplement `def:letters`(iii), Core `def:term-pieces`. -/
def domain (σ : Fin 3 → Finset ι) : Finset ι :=
  Cubes.pieceDomain (fun X : 𝒳 ↦ X.val) L.readingSet (pieceTriple (σ 0) (σ 1) (σ 2)) 3

/-- The index domain `Yι(σ)` of Supplement `def:letters`(iii). -/
def indexDomain (σ : Fin 3 → Finset ι) : Finset ι :=
  Cubes.indexDomain (fun X : 𝒳 ↦ X.val) L.readingSet (pieceTriple (σ 0) (σ 1) (σ 2)) 3

theorem letterDomains_Y (σ : Fin 3 → Finset ι) :
    (t.label.letterDomains 𝒳 L.readingSet σ).Y = L.domain 𝒳 σ := rfl

/-- The last domain lies in the three-layer enlargement of the index domain
(Supplement `lem:letter-pieces`(ii)). -/
theorem domain_subset_enlargeIter_indexDomain (σ : Fin 3 → Finset ι) :
    L.domain 𝒳 σ ⊆ Cubes.enlargeIter 3 (L.indexDomain 𝒳 σ) := by
  exact Cubes.pieceDomain_subset_enlargeIter_indexDomain le_rfl

/-- The domains of the empty triple meet no component (Core `def:left-behind`(K1)).
It suffices to test the last, largest domain. -/
def Away : Prop := ∀ X ∈ 𝒳, Disjoint X (L.domain 𝒳 fun _ ↦ ∅)

@[simp]
theorem away_empty : L.Away ∅ := by
  simp [Away]

/-- The supplied third-configuration reading on the actual domains, with their parameter
cutoffs (Supplement `def:letters`(ii)). The endpoint actions and the transported outer fields
are part of `Φ`. -/
def reading (σ : Fin 3 → Finset ι) (s : Fin 3 → ι → ℂ) : E :=
  Φ (t.label.letterDomains 𝒳 L.readingSet σ)
    (pieceParameters (t.label.letterDomains 𝒳 L.readingSet σ) s)

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The ordinary coefficient of a letter before the exception of Supplement
`def:letters`(iii), with the three successive expansions of Core `def:term-pieces`. -/
def pieceOf (σ : Fin 3 → Finset ι) : E :=
  stagesCoeff I₀ σ (L.reading 𝒳 Φ σ)

open Classical in
/-- The piece of a letter (Supplement `def:letters`(iii)). Only the empty triple away from
all components reads the separate value `a` at the argument. -/
def piece (σ : Fin 3 → Finset ι) : E :=
  if σ = (fun _ ↦ ∅) ∧ L.Away 𝒳 then a else L.pieceOf 𝒳 Φ σ

theorem piece_empty_of_away (h : L.Away 𝒳) :
    L.piece 𝒳 Φ a (fun _ ↦ ∅) = a := by
  exact ite_eq_left ⟨rfl, h⟩

/-- Every other triple has the ordinary coefficient (Supplement `def:letters`(iii)). -/
theorem piece_eq_pieceOf {σ : Fin 3 → Finset ι} (h : ¬(σ = (fun _ ↦ ∅) ∧ L.Away 𝒳)) :
    L.piece 𝒳 Φ a σ = L.pieceOf 𝒳 Φ σ := by
  exact ite_eq_right h

/-- Even the empty triple has the ordinary coefficient when its domains meet a component
(Supplement `def:letters`(iii)). -/
theorem piece_empty_of_meets {X : Finset ι} (hX : X ∈ 𝒳)
    (h : (X ∩ L.domain 𝒳 fun _ ↦ ∅).Nonempty) :
    L.piece 𝒳 Φ a (fun _ ↦ ∅) = L.pieceOf 𝒳 Φ (fun _ ↦ ∅) := by
  apply L.piece_eq_pieceOf
  exact fun he ↦ h.ne_empty (disjoint_iff_inter_eq_empty.1 (he.2 X hX))

variable [CompleteSpace E]

/-- The ordinary empty coefficient at inner parameters one, cut off to its actual regions
(Core `def:term-pieces`(iii)). -/
theorem pieceOf_empty :
    L.pieceOf 𝒳 Φ (fun _ ↦ ∅) =
      L.reading 𝒳 Φ (fun _ ↦ ∅) (fun _ ↦ (I₀).piecewise 1 0) := by
  simp only [pieceOf, stagesCoeff_succ, stagesCoeff_zero, Fin.tail, outerCoeff, coeff_empty]
  rfl

open Classical in
/-- The three sums with precisely the correction of Core `def:left-behind`(K1)
(Supplement `lem:letter-pieces`(i)), without any compatibility assumption. -/
theorem sum_piece_eq_add :
    ∑ u ∈ (I₀)ᶜ.powerset, ∑ v ∈ (I₀)ᶜ.powerset, ∑ w ∈ (I₀)ᶜ.powerset, L.piece 𝒳 Φ a ![u, v, w] =
      (∑ u ∈ (I₀)ᶜ.powerset, ∑ v ∈ (I₀)ᶜ.powerset, ∑ w ∈ (I₀)ᶜ.powerset,
        L.pieceOf 𝒳 Φ ![u, v, w]) +
      if L.Away 𝒳 then a - L.reading 𝒳 Φ (fun _ ↦ ∅) (fun _ ↦ (I₀).piecewise 1 0) else 0 := by
  have hzero (u v w : Finset ι) (i : Fin 3) (hi : ![u, v, w] i ≠ ∅) :
      L.piece 𝒳 Φ a ![u, v, w] - L.pieceOf 𝒳 Φ ![u, v, w] = 0 :=
    sub_eq_zero.mpr (L.piece_eq_pieceOf 𝒳 Φ a fun he ↦ hi (congrFun he.1 i))
  have he : ∅ ∈ (I₀)ᶜ.powerset := mem_powerset.2 (empty_subset _)
  rw [add_comm, ← sub_eq_iff_eq_add]
  simp only [← sum_sub_distrib]
  rw [sum_eq_single_of_mem ∅ he, sum_eq_single_of_mem ∅ he, sum_eq_single_of_mem ∅ he]
  · have hσ : (![∅, ∅, ∅] : Fin 3 → Finset ι) = fun _ ↦ ∅ := by
      funext i
      fin_cases i <;> rfl
    rw [hσ, L.pieceOf_empty]
    by_cases h : L.Away 𝒳
    · rw [ite_eq_left h, L.piece_empty_of_away 𝒳 Φ a h]
    · rw [ite_eq_right h, L.piece_eq_pieceOf 𝒳 Φ a (fun he ↦ h he.2), L.pieceOf_empty, sub_self]
  · exact fun w _ hw ↦ hzero ∅ ∅ w 2 hw
  · exact fun v _ hv ↦ sum_eq_zero fun w _ ↦ hzero ∅ v w 1 hv
  · exact fun u _ hu ↦ sum_eq_zero fun v _ ↦ sum_eq_zero fun w _ ↦ hzero u v w 0 hu

/-! ### Compatibility of the successive readings -/

variable {r : ℝ} {f₁ : ((C.pi k t.label.ord_le).Idx → ℂ) → E}
  {f₂ : Finset (C.pi k t.label.ord_le).Idx →
    ((C.pi k t.label.ord_le).Idx → ℂ) → ((C.pi k t.label.ord_le).Idx → ℂ) → E}
  {f₃ : Finset (C.pi k t.label.ord_le).Idx → Finset (C.pi k t.label.ord_le).Idx →
    ((C.pi k t.label.ord_le).Idx → ℂ) → ((C.pi k t.label.ord_le).Idx → ℂ) →
      ((C.pi k t.label.ord_le).Idx → ℂ) → E}

/-- The analytic and restriction identities used in Supplement `lem:letter-pieces`(i).
The last reading depends on the first two outer sets only. It agrees with the actual
reading for each triple on precisely the parameters read by that coefficient. -/
structure CompatibleReading (r : ℝ) (f₁ : (ι → ℂ) → E)
    (f₂ : Finset ι → (ι → ℂ) → (ι → ℂ) → E)
    (f₃ : Finset ι → Finset ι → (ι → ℂ) → (ι → ℂ) → (ι → ℂ) → E) : Prop where
  /-- Parameters one are in the open polydisc. -/
  one_lt : 1 < r
  /-- Analyticity at the first expansion. -/
  first : AnalyticOnNhd ℂ f₁ (ball 0 r)
  /-- Analyticity at the second expansion. -/
  second : ∀ u ⊆ (I₀)ᶜ, AnalyticOnNhd ℂ (fun s : Fin 2 → ι → ℂ ↦ f₂ u (s 0) (s 1)) (ball 0 r)
  /-- Analyticity at the third expansion. -/
  third : ∀ u ⊆ (I₀)ᶜ, ∀ v ⊆ (I₀)ᶜ,
    AnalyticOnNhd ℂ (fun s : Fin 3 → ι → ℂ ↦ f₃ u v (s 0) (s 1) (s 2)) (ball 0 r)
  /-- The second configuration restricts the member it replaces. -/
  second_one : ∀ u ⊆ (I₀)ᶜ, ∀ s ∈ ball (0 : ι → ℂ) r, (∀ i ∉ u ∪ I₀, s i = 0) →
    f₂ u s 1 = f₁ s
  /-- The first configuration restricts the member it replaces. -/
  third_one : ∀ u ⊆ (I₀)ᶜ, ∀ v ⊆ (I₀)ᶜ, ∀ s ∈ ball (0 : ι → ℂ) r, (∀ i ∉ u ∪ I₀, s i = 0) →
    ∀ z ∈ ball (0 : ι → ℂ) r, (∀ i ∉ v ∪ I₀, z i = 0) → f₃ u v s z 1 = f₂ u s z
  /-- Analyticity on the domains of the piece. -/
  actual : ∀ u ⊆ (I₀)ᶜ, ∀ v ⊆ (I₀)ᶜ, ∀ w ⊆ (I₀)ᶜ,
    AnalyticOnNhd ℂ (L.reading 𝒳 Φ ![u, v, w]) (ball 0 r)
  /-- Locality on the restricted parameters of this triple. -/
  agree : ∀ u ⊆ (I₀)ᶜ, ∀ v ⊆ (I₀)ᶜ, ∀ w ⊆ (I₀)ᶜ, ∀ s ∈ admissibleParams I₀ ![u, v, w] r,
    L.reading 𝒳 Φ ![u, v, w] s = f₃ u v (s 0) (s 1) (s 2)

omit [CompleteSpace E] in
/-- Constant readings, including nonzero ones, satisfy all the restriction identities of
Supplement `lem:letter-pieces`(i) for any family of components. -/
theorem compatibleReading_const (hr : 1 < r) :
    L.CompatibleReading 𝒳 (fun _ _ ↦ a) r (fun _ ↦ a) (fun _ _ _ ↦ a)
      (fun _ _ _ _ _ ↦ a) := by
  exact
    { one_lt := hr
      first := analyticOnNhd_const
      second := fun _ _ ↦ analyticOnNhd_const
      third := fun _ _ _ _ ↦ analyticOnNhd_const
      second_one := fun _ _ _ _ _ ↦ rfl
      third_one := fun _ _ _ _ _ _ _ _ _ _ ↦ rfl
      actual := fun _ _ _ _ _ _ ↦ analyticOnNhd_const
      agree := fun _ _ _ _ _ _ _ _ ↦ rfl }

/-- The plain-chain identity needed only when no component is met
(Supplement `lem:letter-pieces`(i)). -/
def PlainAgreement : Prop :=
  L.Away 𝒳 → L.reading 𝒳 Φ (fun _ ↦ ∅) (fun _ ↦ (I₀).piecewise 1 0) = a

/-- The actual coefficient equals the coefficient of the reading independent of the last
outer set (Supplement `lem:letter-pieces`(i), Core `def:term-pieces`(ii)). -/
theorem pieceOf_eq_stagesCoeff (h : L.CompatibleReading 𝒳 Φ r f₁ f₂ f₃)
    {u v w : Finset ι} (hu : u ⊆ (I₀)ᶜ) (hv : v ⊆ (I₀)ᶜ) (hw : w ⊆ (I₀)ᶜ) :
    L.pieceOf 𝒳 Φ ![u, v, w] =
      stagesCoeff I₀ ![u, v, w] (fun s ↦ f₃ u v (s 0) (s 1) (s 2)) := by
  exact stagesCoeff_congr h.one_lt (h.actual u hu v hv w hw) (h.third u hu v hv)
    (h.agree u hu v hv w hw)

/-- Summing all three expansions at compatible readings recovers the value at parameters one.
The K1 correction vanishes by plain-chain agreement (Supplement `lem:letter-pieces`(i)). -/
theorem sum_piece (h : L.CompatibleReading 𝒳 Φ r f₁ f₂ f₃) (hp : L.PlainAgreement 𝒳 Φ a) :
    ∑ u ∈ (I₀)ᶜ.powerset, ∑ v ∈ (I₀)ᶜ.powerset, ∑ w ∈ (I₀)ᶜ.powerset,
      L.piece 𝒳 Φ a ![u, v, w] = f₁ 1 := by
  classical
  rw [L.sum_piece_eq_add]
  have hc : (if L.Away 𝒳 then a - L.reading 𝒳 Φ (fun _ ↦ ∅)
      (fun _ ↦ (I₀).piecewise 1 0) else 0) = 0 := by
    split
    · rename_i haway
      rw [hp haway, sub_self]
    · rfl
  rw [hc, add_zero]
  refine Eq.trans ?_ (sum_stagesCoeff_three (N := I₀) h.one_lt h.first h.second h.third
    h.second_one h.third_one)
  refine sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ sum_congr rfl fun w hw ↦ ?_
  exact L.pieceOf_eq_stagesCoeff 𝒳 Φ h (mem_powerset.1 hu) (mem_powerset.1 hv)
    (mem_powerset.1 hw)

/-- Supplement `lem:letter-pieces`(i) at compatible readings, given the identification
at the old background by chain reality and covariance. -/
theorem sum_piece_eq_atBackground (π : ∀ c, UnitaryRep G (d c)) (hG : G.LieInput)
    (b : ℂ) (x : t.Field) (h : L.CompatibleReading 𝒳 Φ r f₁ f₂ f₃)
    (hp : L.PlainAgreement 𝒳 Φ a) (hbg : f₁ 1 = L.atBackground π hG b x) :
    ∑ u ∈ (I₀)ᶜ.powerset, ∑ v ∈ (I₀)ᶜ.powerset, ∑ w ∈ (I₀)ᶜ.powerset,
      L.piece 𝒳 Φ a ![u, v, w] = L.atBackground π hG b x := by
  exact (L.sum_piece 𝒳 Φ a h hp).trans hbg

/-! ### Bounds at a supplied reading -/

/-- The ordinary branch of Supplement `eq:letter-piece`, given the conjugation bound and
the dependence on reached cubes of each expansion. -/
theorem norm_piece_le {σ : Fin 3 → Finset ι} (h : ¬(σ = (fun _ ↦ ∅) ∧ L.Away 𝒳))
    {Γ : SimpleGraph ι} {A : Fin 3 → Finset ι} {M ε κ₁ : ℝ} (hκ : 1 ≤ κ₁)
    (hf : AnalyticOnNhd ℂ (L.reading 𝒳 Φ σ) (ball 0 (Real.exp κ₁)))
    (hM : ∀ s ∈ admissibleParams I₀ σ (Real.exp κ₁),
      ‖L.reading 𝒳 Φ σ s‖ ≤ M * Real.exp ε)
    (hdep : ∀ j, ∀ s ∈ admissibleParams I₀ σ (Real.exp κ₁),
      DependsOnReached (fun S ↦ Γ.touchingPart S (A j)) (σ j ∪ I₀) (Real.exp κ₁)
        fun z ↦ L.reading 𝒳 Φ σ (Function.update s j z)) :
    ‖L.piece 𝒳 Φ a σ‖ ≤ M * Real.exp ε *
      Real.exp (-(κ₁ - 1) * ∑ j, (#(σ j) + joinNumber Γ (A j) I₀ (σ j) : ℕ)) := by
  rw [L.piece_eq_pieceOf 𝒳 Φ a h]
  exact norm_stagesCoeff_le_exp_joinNumber hκ hf hM hdep

omit [CompleteSpace E] in
/-- The exceptional piece only needs the bound at the argument (Supplement `eq:letter-piece`). -/
theorem norm_piece_empty_le_of_away (h : L.Away 𝒳) {M : ℝ} (ha : ‖a‖ ≤ M) :
    ‖L.piece 𝒳 Φ a (fun _ ↦ ∅)‖ ≤ M := by
  rwa [L.piece_empty_of_away 𝒳 Φ a h]

end Letter

end DressedLoopForm

end CoreLean.WilsonLoop

