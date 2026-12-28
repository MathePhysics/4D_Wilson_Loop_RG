module

public import CoreLean.WilsonLoop.Core.ReadPart

@[expose] public section

/-!
# The family of boundary terms of a part

Core, `def:other-terms`(ii), (iii), and `thm:step-density`(iii): a family of boundary terms from functions `val X` which are formed at the arguments of the
sets `Dat X`. The term is read at the normal form of its arguments (`BdArgs.normal`), so that it depends on them where a boundary term may read them only. Its
domain consists of the admissible arguments whose transforms by the gauge transformations with values in `G`, for which the rotation stays admissible, lie in
`Dat X` in normal form.

* `BoundaryFamily.ofRead`: the family; `BoundaryFamily.ofRead_apply`: its values.
* `BoundaryFamily.isBounded_ofRead`: it is a family of boundary terms with the bound of its parts.
* `BoundaryFamily.readsOn_ofRead`, `readsRotatedFields_ofRead`, `pendingFree_ofRead`, `isRealOnReal_ofRead`: the further clauses of a density.
-/

open Finset

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n j : ℕ} [NeZero n] {G : GaugeGroup N} {P : Type*} {π : CubeGrid n}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Classical in
/-- The fluctuation fields of the scales `i ≤ j`. -/
def cutForms (j : ℕ) (F : ScaleForms N n) : ScaleForms N n := fun i => if i ≤ j then F i else 0

omit [NeZero n] in
theorem cutForms_of_le {F : ScaleForms N n} {i : ℕ} (hi : i ≤ j) : cutForms j F i = F i := ite_eq_left hi

omit [NeZero n] in
theorem cutForms_congr {F F' : ScaleForms N n} (h : ∀ i ≤ j, F i = F' i) : cutForms j F = cutForms j F' := by
  funext i
  unfold cutForms
  split_ifs with hi
  exacts [h i hi, rfl]

omit [NeZero n] in
theorem cutForms_mem {F : ScaleForms N n} (h : ∀ i μ x, F i μ x ∈ G.lie) (i : ℕ) (μ : Fin 4) (x : Site n) : cutForms j F i μ x ∈ G.lie := by
  unfold cutForms
  split_ifs
  exacts [h i μ x, G.zero_mem_lie]

/-- A gauge transformation with values in `G` keeps the bounds of a rotation. -/
theorem AdBound.mul_left {g r : GLN} (hg : g ∈ G.carrier) {c : ℝ} (h : AdBound r c) : AdBound (g * r) c := fun Z => by
  refine ⟨?_, ?_⟩
  · rw [Ad_mul, SmallPlaquettes.norm_Ad_unitary G hg]
    exact (h Z).1
  · rw [_root_.mul_inv_rev, Ad_mul]
    refine (h _).2.trans_eq ?_
    rw [SmallPlaquettes.norm_Ad_unitary G (G.carrier.inv_mem hg)]

variable {Ω : ℕ → Finset (Site n)} {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {S : ℕ → Set (Fin 4 × Site n)}

omit [NeZero n] in
theorem IsRotation.gauge (hle : G.carrier ≤ G.complexified) {Y : Finset (Site n)} {r : Site n → GLN} (h : IsRotation G Ω ρ j Y r) {u : Site n → GLN}
    (hu : ∀ x, u x ∈ G.carrier) : IsRotation G Ω ρ j Y (u * r) := fun x hx =>
  ⟨G.complexified.mul_mem (hle (hu x)) (h x hx).1, fun i h1 h2 h3 h4 => ((h x hx).2 i h1 h2 h3 h4).mul_left (hu x)⟩

omit [NeZero n] in
theorem IsBoundaryField.gauge (hG : G.LieInput) (hle : G.carrier ≤ G.complexified) {Sb : ℕ → Set (Fin 4 × Site n)} {h : Fin j → Form1 N n}
    (hh : IsBoundaryField G ρ j Sb h) {u : Site n → GLN} (hu : ∀ x, u x ∈ G.carrier) : IsBoundaryField G ρ j Sb (adForms u h) := fun i μ x hx =>
  ⟨GaugeGroup.Ad_mem_lieC hG (hle (hu x)) (hh i μ x hx).1, (SmallPlaquettes.norm_Ad_unitary G (hu x) _).trans_lt (hh i μ x hx).2⟩

namespace BoundaryFamily

variable (G) (w k : ℕ) (geo) (S) (Ω) (ρ) (W : Finset (Site n)) (adm : Finset π.Idx → Set (Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ))
  (Dat : (X : Finset π.Idx) → ScaleForms N n → P → Set (BdArgs N n j (geo.support w k X)))
  (val : (X : Finset π.Idx) → ScaleForms N n → P → BdArgs N n j (geo.support w k X) → ℂ)

/-- The bonds at which a term reads the boundary field. -/
abbrev readBonds (X : Finset π.Idx) (i : Fin j) : Set (Fin 4 × Site n) := geo.reachBondsIn S w k X (i + 1)

/-- **The domain of a term which is formed on the sets `Dat X`.** -/
def readDomain (X : Finset π.Idx) (F : ScaleForms N n) (p : P) : Set (BdArgs N n j (geo.support w k X)) :=
  {t | t.2.1 ∈ adm X ∧ IsRotation G Ω ρ j (geo.support w k X) t.2.1 ∧ IsBoundaryField G ρ j (geo.boundaryBondsIn S (geo.support w k X)) t.2.2 ∧
    ∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → u * t.2.1 ∈ adm X → (t.gauge u).normal W (readBonds geo S w k X) ∈ Dat X (cutForms j F) p}

open Classical in
/-- **The family of boundary terms of functions formed on the sets `Dat X`**, with the value `0` off the domain. -/
def ofRead : BoundaryFamily N π j P where
  width := w
  range := k
  support := geo.support w k
  domain := readDomain G Ω ρ geo S w k W adm Dat
  toFun X q F p r h := if (q, r, h) ∈ readDomain G Ω ρ geo S w k W adm Dat X F p then
    val X (cutForms j F) p (BdArgs.normal W (readBonds geo S w k X) (q, r, h)) else 0

variable {G w k geo S Ω ρ W adm Dat val} {X : Finset π.Idx} {F : ScaleForms N n} {p : P}

/-- The value at the arguments of the domain. -/
theorem ofRead_apply {t : BdArgs N n j (geo.support w k X)} (ht : t ∈ readDomain G Ω ρ geo S w k W adm Dat X F p) :
    (ofRead G Ω ρ geo S w k W adm Dat val) X t.1 F p t.2.1 t.2.2 = val X (cutForms j F) p (t.normal W (readBonds geo S w k X)) := ite_eq_left ht

theorem normal_mem {t : BdArgs N n j (geo.support w k X)} (ht : t ∈ readDomain G Ω ρ geo S w k W adm Dat X F p) :
    t.normal W (readBonds geo S w k X) ∈ Dat X (cutForms j F) p := by
  have h := ht.2.2.2 1 (fun _ => G.carrier.one_mem) (by rw [one_mul]; exact ht.1)
  rwa [BdArgs.gauge_one] at h

/-- Arguments which agree where a term reads them, with admissible rotations and boundary fields, lie in the domain together, with the same value. -/
theorem ofRead_congr {t t' : BdArgs N n j (geo.support w k X)} (h : BdArgs.Agree W (readBonds geo S w k X) t t')
    (hadm : ∀ r r' : Site n → GLN, (∀ x ∈ geo.support w k X, r x = r' x) → r ∈ adm X → r' ∈ adm X)
    (hh : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn S (geo.support w k X) (i + 1) → t.2.2 i μ x = t'.2.2 i μ x)
    (ht : t ∈ readDomain G Ω ρ geo S w k W adm Dat X F p) : t' ∈ readDomain G Ω ρ geo S w k W adm Dat X F p := by
  refine ⟨hadm _ _ h.r ht.1, fun x hx => h.r x hx ▸ ht.2.1 x hx, fun i μ x hx => hh i μ x hx ▸ ht.2.2.1 i μ x hx, fun u hu ha => ?_⟩
  rw [← (h.gauge u).normal_eq]
  exact ht.2.2.2 u hu (hadm _ _ (fun x hx => congrArg (u x * ·) (h.r x hx).symm) ha)

theorem ofRead_congr' {t t' : BdArgs N n j (geo.support w k X)} (h : BdArgs.Agree W (readBonds geo S w k X) t t')
    (hadm : ∀ r r' : Site n → GLN, (∀ x ∈ geo.support w k X, r x = r' x) → r ∈ adm X → r' ∈ adm X)
    (hh : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn S (geo.support w k X) (i + 1) → t.2.2 i μ x = t'.2.2 i μ x) :
    (t ∈ readDomain G Ω ρ geo S w k W adm Dat X F p ↔ t' ∈ readDomain G Ω ρ geo S w k W adm Dat X F p) ∧
      (ofRead G Ω ρ geo S w k W adm Dat val) X t.1 F p t.2.1 t.2.2 = (ofRead G Ω ρ geo S w k W adm Dat val) X t'.1 F p t'.2.1 t'.2.2 := by
  have h1 : t ∈ readDomain G Ω ρ geo S w k W adm Dat X F p ↔ t' ∈ readDomain G Ω ρ geo S w k W adm Dat X F p :=
    ⟨ofRead_congr h hadm hh, ofRead_congr h.symm hadm fun i μ x hx => (hh i μ x hx).symm⟩
  refine ⟨h1, ?_⟩
  by_cases ht : t ∈ readDomain G Ω ρ geo S w k W adm Dat X F p
  · rw [ofRead_apply ht, ofRead_apply (h1.1 ht), h.normal_eq]
  · exact (ite_eq_right ht).trans (ite_eq_right fun h2 => ht (h1.2 h2)).symm

/-- **The family has the properties of `def:other-terms`(ii)**, with the bound of its parts. -/
theorem isBounded_ofRead {𝒟 : Set (Finset π.Idx)} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (geo.support w k X))} {A : Finset π.Idx → Finset (Site n)}
    {B₀ κ : ℝ} (hG : G.LieInput) (hle : G.carrier ≤ G.complexified) (hw : w = 0 ∨ w = 3) (hk : k ≤ geo.maxRange) (hρ : ρ.IsValid j)
    (hreach : ∀ X ∈ 𝒟, ∀ B ∈ geo.fieldReach w k X, B ⊆ geo.support w k X)
    (hadm : ∀ X ∈ 𝒟, ∀ r r' : Site n → GLN, (∀ x ∈ geo.support w k X, r x = r' x) → r ∈ adm X → r' ∈ adm X)
    (h𝔘 : ∀ X ∈ 𝒟, ∀ F p, ∀ t ∈ Dat X F p, (∀ b, t.1.J b ∈ G.lieC) → t.1 ∈ 𝔘 X)
    (h𝔘c : ∀ X ∈ 𝒟, ∀ q q' : PairOn N (geo.support w k X), (∀ b, b.1 ∈ bondsIn (geo.support w k X ∩ W) → q.U b = q'.U b) →
      (∀ b, b.1 ∈ bondsIn (geo.support w k X ∩ W) → b.1 ∈ innerBondsIn (geo.support w k X ∩ W) → q.J b = q'.J b) → (∀ b, q'.J b ∈ G.lieC) → q ∈ 𝔘 X → q' ∈ 𝔘 X)
    (h : ∀ X ∈ 𝒟, IsReadPart G W (readBonds geo S w k X) (A X) (Dat X) (val X) (B₀ * Real.exp (-κ * π.linSize X))) :
    (ofRead G Ω ρ geo S w k W adm Dat val).IsBounded G 𝒟 𝔘 Ω ρ geo S adm B₀ κ where
  width_eq := hw
  range_le := hk
  radii_valid := hρ
  support_eq _ _ := rfl
  domain_subset X hX F p (t : BdArgs N n j (geo.support w k X)) ht hJ := by
    have h1 := normal_mem ht
    have h2 := BdArgs.agree_normal (W := W) (Rb := readBonds geo S w k X) t
    refine h𝔘c X hX _ t.1 h2.U h2.J hJ (h𝔘 X hX _ p _ h1 fun b => ?_)
    show (if _ then _ else _) ∈ _
    split_ifs
    exacts [hJ b, GaugeGroup.lie_subset_lieC G.zero_mem_lie]
  domain_admissible X _ F p (t : BdArgs N n j (geo.support w k X)) ht := ⟨ht.2.1, ht.2.2.1⟩
  gauge_mem X _ F p (t : BdArgs N n j (geo.support w k X)) ht u hu ha := ⟨ha, ht.2.1.gauge hle hu, ht.2.2.1.gauge hG hle hu, fun v hv hva => by
    show BdArgs.normal W (readBonds geo S w k X) ((t.gauge u).gauge v) ∈ Dat X (cutForms j F) p
    rw [BdArgs.gauge_gauge]
    exact ht.2.2.2 (v * u) (fun x => G.carrier.mul_mem (hv x) (hu x)) (by rw [mul_assoc]; exact hva)⟩
  holomorphicAlong X hX F p (φ : PolydiscFamily (BdArgs N n j (geo.support w k X))) _ hφ hm := by
    have h1 := (h X hX).holo (cutForms j F) p ⟨φ.dim, φ.centre, φ.radius, fun z => (φ.toFun z).normal W (readBonds geo S w k X)⟩ (Set.mem_univ _)
      (BdArgs.differentiableOn_normal hφ) fun z hz => ⟨normal_mem (hm hz).1, BdArgs.Complexified.normal (hm hz).2.1 (hm hz).2.2.1 fun i μ x hx =>
        (hm hz).2.2.2 i μ x (geo.reachBondsIn_subset (hreach X hX) _ hx)⟩
    exact h1.congr fun z hz => ofRead_apply (hm hz).1
  gauge_invariant X hX F p (t : BdArgs N n j (geo.support w k X)) ht hr u hu ht' := by
    have hr' : t.Real G := ⟨hr.1, hr.2.2.1, hr.2.2.2⟩
    have h1 := (h X hX).gauge (cutForms j F) p (cutForms_mem hr.2.1) _ (normal_mem ht) hr'.normal u hu _ (normal_mem ht')
      (((BdArgs.agree_normal t).gauge u).trans (BdArgs.agree_normal _).symm)
    exact (ofRead_apply (t := (t.1.gauge u, u * t.2.1, adForms u t.2.2)) ht').trans (h1.trans (ofRead_apply ht).symm)
  rotation_local X hX F p q f r r' hr := ofRead_congr' (t := (q, r, f)) (t' := (q, r', f))
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, hr, fun _ _ _ _ => rfl⟩ (hadm X hX) fun _ _ _ _ => rfl
  boundary_local X hX F p q r f f' hf := ofRead_congr' (t := (q, r, f)) (t' := (q, r, f'))
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun i μ x hx => hf i μ x (geo.reachBondsIn_subset (hreach X hX) _ hx)⟩ (hadm X hX) hf
  boundary_reach X hX F p q r f f' ht ht' hf := by
    have h1 : BdArgs.Agree W (readBonds geo S w k X) (q, r, f) (q, r, f') := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, hf⟩
    exact (ofRead_apply (t := (q, r, f)) ht).trans ((congrArg (val X (cutForms j F) p) h1.normal_eq).trans (ofRead_apply (t := (q, r, f')) ht').symm)
  scale_local X hX F F' hF p := by
    have e := cutForms_congr hF
    have e1 : readDomain G Ω ρ geo S w k W adm Dat X F p = readDomain G Ω ρ geo S w k W adm Dat X F' p := by unfold readDomain; rw [e]
    refine ⟨e1, fun q r f => ?_⟩
    by_cases ht : (q, r, f) ∈ readDomain G Ω ρ geo S w k W adm Dat X F p
    · exact (ofRead_apply (t := (q, r, f)) ht).trans ((congrArg (fun F => val X F p _) e).trans (ofRead_apply (t := (q, r, f)) (e1 ▸ ht)).symm)
    · exact (ite_eq_right ht).trans (ite_eq_right (e1 ▸ ht)).symm
  norm_le X hX F p (t : BdArgs N n j (geo.support w k X)) ht := (congrArg norm (ofRead_apply ht)).trans_le ((h X hX).norm_le _ p _ (normal_mem ht))

/-- The terms read the pairs on `X^♮ ∩ W` only. -/
theorem readsOn_ofRead {𝒟 : Set (Finset π.Idx)}
    (hadm : ∀ X ∈ 𝒟, ∀ r r' : Site n → GLN, (∀ x ∈ geo.support w k X, r x = r' x) → r ∈ adm X → r' ∈ adm X) :
    (ofRead G Ω ρ geo S w k W adm Dat val).ReadsOn 𝒟 W := fun X hX F p r f q q' hq =>
  ofRead_congr' (t := (q, r, f)) (t' := (q', r, f)) ⟨fun b hb => congrFun hq.1 ⟨b.1, hb⟩, fun b hb hi => hq.2 ⟨b.1, hb⟩ hi, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    (hadm X hX) fun _ _ _ _ => rfl

/-- The terms read the rotation through the rotated fluctuation fields and at the anchors only. -/
theorem readsRotatedFields_ofRead {𝒟 : Set (Finset π.Idx)} {A : Finset π.Idx → Finset (Site n)} {b : Finset π.Idx → ℝ}
    (hA : ∀ X ∈ 𝒟, A X ⊆ geo.support w k X)
    (h : ∀ X ∈ 𝒟, IsReadPart G W (readBonds geo S w k X) (A X) (Dat X) (val X) (b X)) :
    (ofRead G Ω ρ geo S w k W adm Dat val).ReadsRotatedFields G 𝒟 A := fun X hX F p q r s f hs ht ht' h1 h2 => by
  classical
  obtain ⟨s', hs'⟩ : ∃ s' : Site n → GLN, s' = fun x => if x ∈ geo.support w k X then s x else 1 := ⟨_, rfl⟩
  have h3 : ∀ x ∈ geo.support w k X, s' x = s x := fun x hx => by rw [hs']; exact ite_eq_left hx
  have h4 : ∀ x, s' x ∈ G.carrier := fun x => by
    rw [hs']
    beta_reduce
    split_ifs
    exacts [hs x, G.carrier.one_mem]
  obtain ⟨t, et⟩ : ∃ t, t = BdArgs.normal W (readBonds geo S w k X) (q, r, f) := ⟨_, rfl⟩
  have e : BdArgs.normal W (readBonds geo S w k X) (q, r * s, f) = (t.1, t.2.1 * s', t.2.2) := by
    refine et ▸ Prod.ext rfl (Prod.ext (funext fun x => ?_) rfl)
    rw [hs']
    show (if x ∈ geo.support w k X then r x * s x else 1) = (if x ∈ geo.support w k X then r x else 1) * if x ∈ geo.support w k X then s x else 1
    split_ifs
    exacts [rfl, (mul_one 1).symm]
  have m1 : t ∈ Dat X (cutForms j F) p := et ▸ normal_mem (t := (q, r, f)) ht
  have m2 : (t.1, t.2.1 * s', t.2.2) ∈ Dat X (cutForms j F) p := e ▸ normal_mem (t := (q, r * s, f)) ht'
  have h5 := (h X hX).rotated (cutForms j F) p t.1 t.2.1 s' t.2.2 h4 m1 m2 (fun i hi hj μ x hx => by rw [h3 x hx, cutForms_of_le hj]; exact h1 i hi hj μ x hx)
    fun y hy => (h3 y (hA X hX hy)).trans (h2 y hy)
  refine (ofRead_apply (t := (q, r * s, f)) ht').trans ((congrArg (val X (cutForms j F) p) e).trans (h5.trans ?_))
  exact (congrArg (val X (cutForms j F) p) et).trans (ofRead_apply (t := (q, r, f)) ht).symm

/-- A term whose construction does not involve the pending variables is free of them. -/
theorem pendingFree_ofRead (h : ∀ F p p', Dat X F p = Dat X F p' ∧ val X F p = val X F p') : (ofRead G Ω ρ geo S w k W adm Dat val).PendingFree X :=
  pendingFree_of_forall _ fun F p p' => by
    have e1 : readDomain G Ω ρ geo S w k W adm Dat X F p = readDomain G Ω ρ geo S w k W adm Dat X F p' := by unfold readDomain; rw [(h _ p p').1]
    refine ⟨e1, fun q r f => ?_⟩
    by_cases ht : (q, r, f) ∈ readDomain G Ω ρ geo S w k W adm Dat X F p
    · exact (ofRead_apply (t := (q, r, f)) ht).trans ((congrFun (h _ p p').2 _).trans (ofRead_apply (t := (q, r, f)) (e1 ▸ ht)).symm)
    · exact (ite_eq_right ht).trans (ite_eq_right (e1 ▸ ht)).symm

/-- The terms are real at real arguments if the functions are. -/
theorem isRealOnReal_ofRead (h : ∀ X F p, (∀ i μ x, F i μ x ∈ G.lie) → ∀ t, t.Real G → t ∈ Dat X F p → (val X F p t).im = 0) :
    (ofRead G Ω ρ geo S w k W adm Dat val).IsRealOnReal G := fun X F p (t : BdArgs N n j (geo.support w k X)) ht hr => by
  have hr' : t.Real G := ⟨hr.1, hr.2.2.1, hr.2.2.2⟩
  exact (congrArg Complex.im (ofRead_apply ht)).trans (h X _ p (cutForms_mem hr.2.1) _ hr'.normal (normal_mem ht))

end BoundaryFamily

end CoreLean.WilsonLoop

end
