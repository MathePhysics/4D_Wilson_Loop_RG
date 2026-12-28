module

public import CoreLean.WilsonLoop.Core.OpenClasses
public import CoreLean.WilsonLoop.Core.BoundaryMove
public import Mathlib.Analysis.Calculus.FDeriv.Pi

@[expose] public section

/-!
# The boundary terms on the support of a label

Core, `def:label`: "for a domain `X` of a term with this label, a pair on `X` is a pair on the bonds of `X ∩ W`". A family of boundary terms is given on the supports `X^♮`,
which can leave the support `W` of the label, and reads the pairs on `X^♮ ∩ W` only (`BoundaryFamily.ReadsOn`). A step uses these terms as functions on `X^♮ ∩ W`.

* `PairOn.extend`, `cutRot`, `BdArgs.cut`: the arguments on `X`, from arguments on `X ∩ W`, with the trivial pair and the rotation `1` off `W`.
* `BoundaryFamily.cut`: the family with the supports `X^♮ ∩ W`.
* `IsBoundaryShape.cut`, `HasOpenDomains.cut`, `ReadsOn.inner_cut`, `ReadsRotatedFields.cut`, `PendingFree.cut`, `VariesBy.cut`: it has the properties of the family.
* `ReadsOn.cut_iff`: its domain and its values at the restrictions of arguments on `X^♮`.
-/

open Set Filter

open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} {j : ℕ} {P : Type*} {X W : Finset (Site n)}

/-! ### The arguments -/

/-- The pair on `X` which is `q` on the bonds of `X ∩ W` and trivial on the others. -/
def PairOn.extend (q : PairOn N (X ∩ W)) : PairOn N X :=
  ⟨fun b => if h : b.1 ∈ bondsIn (X ∩ W) then q.U ⟨b.1, h⟩ else 1, fun b => if h : b.1 ∈ bondsIn (X ∩ W) then q.J ⟨b.1, h⟩ else 0⟩

theorem PairOn.extend_U {q : PairOn N (X ∩ W)} {b : bondsIn X} (h : b.1 ∈ bondsIn (X ∩ W)) : q.extend.U b = q.U ⟨b.1, h⟩ := dite_eq_left h

theorem PairOn.extend_J {q : PairOn N (X ∩ W)} {b : bondsIn X} (h : b.1 ∈ bondsIn (X ∩ W)) : q.extend.J b = q.J ⟨b.1, h⟩ := dite_eq_left h

theorem PairOn.restrict_extend (q : PairOn N (X ∩ W)) : q.extend.restrict Finset.inter_subset_left = q := by
  cases q
  exact congrArg₂ PairOn.mk (funext fun b => dite_eq_left b.2) (funext fun b => dite_eq_left b.2)

/-- The rotation which is `r` on `W` and `1` off `W`. -/
def cutRot (W : Finset (Site n)) (r : Site n → GLN) : Site n → GLN := fun x => if x ∈ W then r x else 1

omit [NeZero n] in
theorem cutRot_of_mem {r : Site n → GLN} {x : Site n} (h : x ∈ W) : cutRot W r x = r x := ite_eq_left h

omit [NeZero n] in
theorem cutRot_mul (u r : Site n → GLN) : cutRot W u * cutRot W r = cutRot W (u * r) := funext fun x => by
  change cutRot W u x * cutRot W r x = cutRot W (u * r) x
  unfold cutRot
  split_ifs
  exacts [rfl, one_mul 1]

omit [NeZero n] in
theorem cutRot_mem {H : Subgroup GLN} {r : Site n → GLN} (hr : ∀ x, r x ∈ H) (x : Site n) : cutRot W r x ∈ H := by
  unfold cutRot
  split_ifs
  exacts [hr x, H.one_mem]

omit [NeZero n] in
/-- A rotation for the support `X`, cut to `W`, is one for `X ∩ W`. -/
theorem IsRotation.of_cutRot {Ω : ℕ → Finset (Site n)} {ρ : BoundaryRadii} {r : Site n → GLN} (h : IsRotation G Ω ρ j X (cutRot W r)) : IsRotation G Ω ρ j (X ∩ W) r := fun x hx => by
  have h3 := h x (Finset.mem_inter.1 hx).1
  rwa [cutRot_of_mem (Finset.mem_inter.1 hx).2] at h3

omit [NeZero n] in
/-- A rotation for `X ∩ W`, cut to `W`, is one for `X`. -/
theorem IsRotation.cutRot {Ω : ℕ → Finset (Site n)} {ρ : BoundaryRadii} (hρ : ρ.IsValid j) {r : Site n → GLN} (h : IsRotation G Ω ρ j (X ∩ W) r) :
    IsRotation G Ω ρ j X (cutRot W r) := fun x hx => by
  by_cases hW : x ∈ W
  · have h3 := h x (Finset.mem_inter.2 ⟨hx, hW⟩)
    rwa [← cutRot_of_mem (W := W) (r := r) hW] at h3
  · have e1 : WilsonLoop.cutRot W r x = 1 := ite_eq_right hW
    rw [e1]
    refine ⟨G.complexified.one_mem, fun i i1 i2 _ _ => adBound_one (le_add_of_nonneg_right ?_)⟩
    have m0 : 0 ≤ ρ.margin := by rcases hρ.margin_eq with e | e <;> rw [e] <;> norm_num
    have m1 := (hρ.rotation_mem i i1 i2).1
    positivity

/-- The arguments on `X` from arguments on `X ∩ W`. -/
def BdArgs.cut (t : BdArgs N n j (X ∩ W)) : BdArgs N n j X := (t.1.extend, cutRot W t.2.1, t.2.2)

variable (N j X W) in
/-- The same map on the ambient spaces. -/
def cutAmbient (a : PairOn.Ambient N (X ∩ W) × (Site n → Mat) × (Fin j → Form1 N n)) : PairOn.Ambient N X × (Site n → Mat) × (Fin j → Form1 N n) :=
  ((fun b => if h : b.1 ∈ bondsIn (X ∩ W) then a.1.1 ⟨b.1, h⟩ else 1, fun b => if h : b.1 ∈ bondsIn (X ∩ W) then a.1.2 ⟨b.1, h⟩ else 0),
    fun x => if x ∈ W then a.2.1 x else 1, a.2.2)

theorem BdArgs.embed_cut (t : BdArgs N n j (X ∩ W)) : t.cut.embed = cutAmbient N j X W t.embed := by
  refine Prod.ext (Prod.ext (funext fun b => ?_) rfl) (Prod.ext (funext fun x => ?_) rfl)
  · exact apply_dite (fun g : GLN => (g : Mat)) _ _ _
  · exact apply_ite (fun g : GLN => (g : Mat)) _ _ _

theorem differentiable_cutAmbient : Differentiable ℂ (cutAmbient N j X W) := by
  refine Differentiable.prodMk (Differentiable.prodMk (differentiable_pi.2 fun b => ?_) (differentiable_pi.2 fun b => ?_)) (Differentiable.prodMk (differentiable_pi.2 fun x => ?_) ?_)
  · by_cases h : b.1 ∈ bondsIn (X ∩ W)
    · simp only [h, dite_true]
      exact differentiable_pi.1 differentiable_id.fst.fst _
    · simp only [h, dite_false]
      exact differentiable_const _
  · by_cases h : b.1 ∈ bondsIn (X ∩ W)
    · simp only [h, dite_true]
      exact differentiable_pi.1 differentiable_id.fst.snd _
    · simp only [h, dite_false]
      exact differentiable_const _
  · by_cases h : x ∈ W
    · simp only [h, ite_true]
      exact differentiable_pi.1 differentiable_id.snd.fst _
    · simp only [h, ite_false]
      exact differentiable_const _
  · exact differentiable_id.snd.snd

theorem BdArgs.Complexified.cut {t : BdArgs N n j (X ∩ W)} (h : t.Complexified G) : t.cut.Complexified G := by
  refine ⟨fun b => ⟨?_, ?_⟩, cutRot_mem h.2.1, h.2.2⟩
  · change (if h : _ then _ else _) ∈ _
    split_ifs
    exacts [(h.1 _).1, G.complexified.one_mem]
  · change (if h : _ then _ else _) ∈ _
    split_ifs
    exacts [(h.1 _).2, GaugeGroup.lie_subset_lieC G.zero_mem_lie]

/-! ### The family -/

variable {π : CubeGrid n}

/-- The sets of a label with the supports `X^♮ ∩ W`. -/
def BoundaryGeometry.cut (geo : BoundaryGeometry π) (W : Finset (Site n)) : BoundaryGeometry π := { geo with support := fun w k X => geo.support w k X ∩ W }

/-- **A family of boundary terms on the support `W` of its label**: the term of `X` is read at the pairs on `X^♮ ∩ W`, extended by the trivial pair. -/
def BoundaryFamily.cut (B : BoundaryFamily N π j P) (W : Finset (Site n)) : BoundaryFamily N π j P where
  width := B.width
  range := B.range
  support X := B.support X ∩ W
  domain X F p := {t | BdArgs.cut (X := B.support X) t ∈ B.domain X F p}
  toFun X q F p r h := B X q.extend F p (cutRot W r) h

variable {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))} {Ω : ℕ → Finset (Site n)} {ρ : BoundaryRadii}
  {geo : BoundaryGeometry π} {S : ℕ → Set (Fin 4 × Site n)}

omit [NeZero n] in
/-- The bonds of the boundary fields with both ends in `W`: those of `X^♮` are those of `X^♮ ∩ W`. -/
theorem BoundaryGeometry.boundaryBondsIn_cut {i : ℕ} (hS : ∀ b ∈ S i, b.2 ∈ W ∧ b.2 + geo.bondLength i • unit n b.1 ∈ W) (Y : Finset (Site n)) :
    (geo.cut W).boundaryBondsIn S (Y ∩ W) i = geo.boundaryBondsIn S Y i :=
  Set.ext fun b => ⟨fun h => ⟨h.1, (Finset.mem_inter.1 h.2.1).1, (Finset.mem_inter.1 h.2.2).1⟩,
    fun h => ⟨h.1, Finset.mem_inter.2 ⟨h.2.1, (hS b h.1).1⟩, Finset.mem_inter.2 ⟨h.2.2, (hS b h.1).2⟩⟩⟩

/-- **The domain and the value of a term** at two pairs which agree on the bonds of `X^♮ ∩ W`. -/
theorem BoundaryFamily.ReadsOn.congr (hR : B.ReadsOn 𝒟 W) {X : Finset π.Idx} (hX : X ∈ 𝒟) {q q' : PairOn N (B.support X)}
    (hU : ∀ b : bondsIn (B.support X), b.1 ∈ bondsIn (B.support X ∩ W) → q.U b = q'.U b)
    (hJ : ∀ b : bondsIn (B.support X), b.1 ∈ bondsIn (B.support X ∩ W) → b.1 ∈ innerBondsIn (B.support X ∩ W) → q.J b = q'.J b) (F : ScaleForms N n) (p : P) (r : Site n → GLN)
    (h : Fin j → Form1 N n) : ((q, r, h) ∈ B.domain X F p ↔ (q', r, h) ∈ B.domain X F p) ∧ B X q F p r h = B X q' F p r h :=
  hR X hX F p r h q q' ⟨funext fun b => hU ⟨b.1, _⟩ b.2, fun b hb => hJ ⟨b.1, _⟩ b.2 hb⟩

/-- **The domain and the value of the cut term at the restriction of arguments on `X^♮`** with a rotation which is `1` off `W`. -/
theorem BoundaryFamily.ReadsOn.cut_iff (hR : B.ReadsOn 𝒟 W) {X : Finset π.Idx} (hX : X ∈ 𝒟) (q : PairOn N (B.support X)) (F : ScaleForms N n) (p : P) (r : Site n → GLN)
    (h : Fin j → Form1 N n) :
    ((show PairOn N ((B.cut W).support X) from q.restrict Finset.inter_subset_left, r, h) ∈ (B.cut W).domain X F p ↔ (q, cutRot W r, h) ∈ B.domain X F p) ∧
      (B.cut W) X (q.restrict Finset.inter_subset_left) F p r h = B X q F p (cutRot W r) h :=
  hR.congr hX (fun _ hb => PairOn.extend_U hb) (fun _ hb _ => PairOn.extend_J hb) F p (cutRot W r) h

/-- **The cut family has the properties of `def:other-terms`(ii)**, if the bonds of the boundary fields have their ends in `W`. -/
theorem BoundaryFamily.IsBoundaryShape.cut {adm : Finset π.Idx → Set (Site n → GLN)} (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo S adm) (hR : B.ReadsOn 𝒟 W)
    (hS : ∀ i, 1 ≤ i → i ≤ j → ∀ b ∈ S i, b.2 ∈ W ∧ b.2 + geo.bondLength i • unit n b.1 ∈ W) :
    (B.cut W).IsBoundaryShape G 𝒟 (fun X => PairOn.extend ⁻¹' 𝔘 X) Ω ρ (geo.cut W) S (fun X => cutRot W ⁻¹' adm X) := by
  have hbd : ∀ (i : Fin j) (Y : Finset (Site n)), (geo.cut W).boundaryBondsIn S (Y ∩ W) (i + 1) = geo.boundaryBondsIn S Y (i + 1) := fun i Y =>
    BoundaryGeometry.boundaryBondsIn_cut (hS _ (Nat.le_add_left 1 i) i.2) Y
  -- the transform of the extended arguments
  have hg : ∀ X ∈ 𝒟, ∀ F p, ∀ t : BdArgs N n j (B.support X ∩ W), ∀ u : Site n → GLN,
      ((t.cut.1.gauge (cutRot W u), cutRot W u * t.cut.2.1, adForms (cutRot W u) t.cut.2.2) ∈ B.domain X F p ↔
        BdArgs.cut (X := B.support X) (t.1.gauge u, u * t.2.1, adForms u t.2.2) ∈ B.domain X F p) ∧
      B X (t.cut.1.gauge (cutRot W u)) F p (cutRot W u * t.cut.2.1) (adForms (cutRot W u) t.cut.2.2) =
        B X (t.1.gauge u).extend F p (cutRot W (u * t.2.1)) (adForms u t.2.2) := fun X hX F p t u => by
    have e1 : ∀ b : bondsIn (B.support X), b.1 ∈ bondsIn (B.support X ∩ W) → cutRot W u b.1.2 = u b.1.2 ∧ cutRot W u (b.1.2 + unit n b.1.1) = u (b.1.2 + unit n b.1.1) := fun b hb =>
      ⟨cutRot_of_mem (Finset.mem_inter.1 (mem_bondsIn.1 hb).1).2, cutRot_of_mem (Finset.mem_inter.1 (mem_bondsIn.1 hb).2).2⟩
    have h1 := hR.congr hX (q := t.cut.1.gauge (cutRot W u)) (q' := (t.1.gauge u).extend) (fun b hb => by
      rw [PairOn.extend_U hb]
      change cutRot W u b.1.2 * t.1.extend.U b * (cutRot W u (b.1.2 + unit n b.1.1))⁻¹ = _
      rw [(e1 b hb).1, (e1 b hb).2, PairOn.extend_U hb]
      rfl) (fun b hb _ => by
      rw [PairOn.extend_J hb]
      change Ad (cutRot W u b.1.2) (t.1.extend.J b) = _
      rw [(e1 b hb).1, PairOn.extend_J hb]
      rfl) F p (cutRot W (u * t.2.1)) (adForms (cutRot W u) t.2.2)
    have h2 := hB.boundary_local X hX F p (t.1.gauge u).extend (cutRot W (u * t.2.1)) (adForms (cutRot W u) t.2.2) (adForms u t.2.2) fun i μ x hx => by
      change Ad (cutRot W u x) (t.2.2 i μ x) = Ad (u x) (t.2.2 i μ x)
      rw [cutRot_of_mem (hS _ (Nat.le_add_left 1 i) i.2 _ hx.1).1]
    have e2 : cutRot W u * t.cut.2.1 = cutRot W (u * t.2.1) := cutRot_mul u t.2.1
    rw [e2]
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  have hreal : ∀ X, ∀ F, ∀ t : BdArgs N n j (B.support X ∩ W), IsRealArg G t.1 F t.2.1 t.2.2 → IsRealArg G t.cut.1 F t.cut.2.1 t.cut.2.2 := fun X F t ht =>
    ⟨fun b => ⟨by
      change (if h : _ then _ else _) ∈ _
      split_ifs
      exacts [(ht.1 _).1, G.carrier.one_mem], by
      change (if h : _ then _ else _) ∈ _
      split_ifs
      exacts [(ht.1 _).2, G.zero_mem_lie]⟩, ht.2.1, cutRot_mem ht.2.2.1, ht.2.2.2⟩
  exact {
    width_eq := hB.width_eq
    range_le := hB.range_le
    radii_valid := hB.radii_valid
    support_eq := fun X hX => congrArg (· ∩ W) (hB.support_eq X hX)
    domain_subset := fun X hX F p t ht hJ => hB.domain_subset X hX F p _ ht fun b => by
      change (if h : _ then _ else _) ∈ _
      split_ifs
      exacts [hJ _, GaugeGroup.lie_subset_lieC G.zero_mem_lie]
    domain_admissible := fun X hX F p t ht => by
      obtain ⟨h1, h2⟩ := hB.domain_admissible X hX F p _ ht
      exact ⟨IsRotation.of_cutRot h1, fun i μ x hx => h2 i μ x ((Set.ext_iff.1 (hbd i _) _).1 hx)⟩
    gauge_mem := fun X hX F p t ht u hu ha => ((hg X hX F p t u).1).1 (hB.gauge_mem X hX F p _ ht (cutRot W u) (cutRot_mem hu)
      (Set.mem_of_eq_of_mem (cutRot_mul u t.2.1) ha))
    holomorphicAlong := fun X hX F p φ _ hφ hm => by
      refine hB.holomorphicAlong X hX F p ⟨φ.dim, φ.centre, φ.radius, fun z => BdArgs.cut (X := B.support X) (φ.toFun z)⟩ (Set.mem_univ _) ?_ fun z hz => ⟨(hm hz).1, ?_⟩
      · exact ((differentiable_cutAmbient (N := N) (j := j) (X := B.support X) (W := W)).comp_differentiableOn hφ).congr fun z _ => BdArgs.embed_cut (X := B.support X) (φ.toFun z)
      · obtain ⟨-, k1, k2, k3⟩ := hm hz
        refine ⟨fun b => ⟨?_, ?_⟩, cutRot_mem k2, fun i μ x hx => k3 i μ x ((Set.ext_iff.1 (hbd i _) _).2 hx)⟩
        · change (if h : _ then _ else _) ∈ _
          split_ifs
          exacts [(k1 _).1, G.complexified.one_mem]
        · change (if h : _ then _ else _) ∈ _
          split_ifs
          exacts [(k1 _).2, GaugeGroup.lie_subset_lieC G.zero_mem_lie]
    gauge_invariant := fun X hX F p t ht hr u hu ht' => ((hg X hX F p t u).2).symm.trans
      (hB.gauge_invariant X hX F p _ ht (hreal X F t hr) (cutRot W u) (cutRot_mem hu) (((hg X hX F p t u).1).2 ht'))
    rotation_local := fun X hX F p q h r r' hr => hB.rotation_local X hX F p q.extend h (cutRot W r) (cutRot W r') fun x hx => by
      unfold cutRot
      split_ifs with hW
      exacts [hr x (Finset.mem_inter.2 ⟨hx, hW⟩), rfl]
    boundary_local := fun X hX F p q r h h' hh => hB.boundary_local X hX F p q.extend (cutRot W r) h h' fun i μ x hx => hh i μ x ((Set.ext_iff.1 (hbd i _) _).2 hx)
    boundary_reach := fun X hX F p q r h h' h1 h2 hh => hB.boundary_reach X hX F p q.extend (cutRot W r) h h' h1 h2 hh
    scale_local := fun X hX F F' hF p => ⟨Set.ext fun t => Set.ext_iff.1 (hB.scale_local X hX F F' hF p).1 _, fun q r h => (hB.scale_local X hX F F' hF p).2 q.extend (cutRot W r) h⟩ }

/-- **The cut family has open domains.** -/
theorem BoundaryFamily.HasOpenDomains.cut {adm : Finset π.Idx → Set (Site n → GLN)} (hO : B.HasOpenDomains G 𝒟 Ω ρ geo S adm) (hρ : ρ.IsValid j)
    (hS : ∀ i, 1 ≤ i → i ≤ j → ∀ b ∈ S i, b.2 ∈ W ∧ b.2 + geo.bondLength i • unit n b.1 ∈ W) :
    (B.cut W).HasOpenDomains G 𝒟 Ω ρ (geo.cut W) S (fun X => cutRot W ⁻¹' adm X) := fun X hX F p (t : BdArgs N n j (B.support X ∩ W)) ht hc => by
  have h1 := hO X hX F p (t.cut (X := B.support X)) ht hc.cut
  rw [BdArgs.embed_cut] at h1
  refine ((differentiable_cutAmbient (N := N) (j := j) (X := B.support X) (W := W)).continuous.continuousAt.eventually h1).mono fun a ha t' ht' hc' hC => ?_
  obtain ⟨k1, k2, k3⟩ := hC
  refine ha (t'.cut (X := B.support X)) (by rw [← ht']; exact BdArgs.embed_cut t') hc'.cut ⟨k1, k2.cutRot hρ, fun i μ x hx => k3 i μ x ?_⟩
  exact (Set.ext_iff.1 (BoundaryGeometry.boundaryBondsIn_cut (hS _ (Nat.le_add_left 1 i) i.2) (B.support X)) _).2 hx

/-- The cut terms read the second entry at the interior bonds of `X^♮ ∩ W`. -/
theorem BoundaryFamily.ReadsOn.inner_cut (hR : B.ReadsOn 𝒟 W) {X : Finset π.Idx} (hX : X ∈ 𝒟) (F : ScaleForms N n) (p : P) (q q' : PairOn N (B.support X ∩ W)) (r : Site n → GLN)
    (h : Fin j → Form1 N n) (hU : q.U = q'.U) (hJ : ∀ b, b.1 ∈ innerBondsIn (B.support X ∩ W) → q.J b = q'.J b) :
    ((show PairOn N ((B.cut W).support X) from q, r, h) ∈ (B.cut W).domain X F p ↔ (show PairOn N ((B.cut W).support X) from q', r, h) ∈ (B.cut W).domain X F p) ∧
      (B.cut W) X q F p r h = (B.cut W) X q' F p r h :=
  hR.congr hX (fun _ hb => (PairOn.extend_U hb).trans ((congrFun hU _).trans (PairOn.extend_U hb).symm))
    (fun _ hb hb' => (PairOn.extend_J hb).trans ((hJ _ hb').trans (PairOn.extend_J hb).symm)) F p (cutRot W r) h

/-- **The cut terms are functions of the rotated fluctuation fields**, and of the rotation at the anchors. -/
theorem BoundaryFamily.ReadsRotatedFields.cut {anchors : Finset π.Idx → Finset (Site n)} (h : B.ReadsRotatedFields G 𝒟 anchors) :
    (B.cut W).ReadsRotatedFields G 𝒟 (fun X => anchors X ∩ W) := fun X hX F p q r s h' hs h1 h2 hF ha => by
  have e : cutRot W (r * s) = cutRot W r * cutRot W s := (cutRot_mul r s).symm
  have h2' : (q.extend, cutRot W r * cutRot W s, h') ∈ B.domain X F p := e ▸ h2
  refine (congrArg (fun r' => B X q.extend F p r' h') e).trans (h X hX F p q.extend (cutRot W r) (cutRot W s) h' (cutRot_mem hs) h1 h2' (fun i i1 i2 μ x hx => ?_) fun y hy => ?_)
  · unfold cutRot
    split_ifs with hW
    exacts [hF i i1 i2 μ x (Finset.mem_inter.2 ⟨hx, hW⟩), Ad_one _]
  · unfold cutRot
    split_ifs with hW
    exacts [ha y (Finset.mem_inter.2 ⟨hy, hW⟩), rfl]

/-- A cut term does not depend on the pending variables if the term does not. -/
theorem BoundaryFamily.PendingFree.cut {X : Finset π.Idx} (h : B.PendingFree X) : (B.cut W).PendingFree X := fun F p p' =>
  ⟨Set.ext fun _ => Set.ext_iff.1 (h F p p').1 _, fun q r h' => (h F p p').2 q.extend (cutRot W r) h'⟩

/-- **The variation of a cut term** along the families whose extensions to `X^♮` are in the class `𝒜` is that of the term along `𝒜`. -/
theorem BoundaryFamily.VariesBy.cut {X : Finset π.Idx} {𝒜 : Set (PolydiscFamily (BdArgs N n j (B.support X)))} {b : ℝ} (h : B.VariesBy X 𝒜 b) :
    (B.cut W).VariesBy X {φ : PolydiscFamily (BdArgs N n j (B.support X ∩ W)) | φ.map (BdArgs.cut (X := B.support X)) ∈ 𝒜} b := fun F p φ hφ hhol hm s hs s' hs' => by
  refine h F p (φ.map (BdArgs.cut (X := B.support X))) hφ ?_ (fun z hz => hm hz) s hs s' hs'
  exact ((differentiable_cutAmbient (N := N) (j := j) (X := B.support X) (W := W)).comp_differentiableOn hhol).congr fun z _ => BdArgs.embed_cut (X := B.support X) (φ.toFun z)

end CoreLean.WilsonLoop

end
