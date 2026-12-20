import CoreLean.GridProd3
import CoreLean.GD5

/-! # The diagonal products of families under grid maps

`FamTransport.diag`: the products along the diagonal tuples of `prod_diag` (`pdgW0`, `pdgK0`: linked tuples whose
factors of one cube carry the cube of the factor `i₀`, with the restrictions of that cube) correspond to the products
along the corresponding tuples when the factors, the cubes of the factors and the restrictions correspond.
* `chainComp_transport`, `tupleWalk_X`, `FamTransport.diag`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal

/-- **A composite of transported factors is the transported composite.** -/
lemma chainComp_transport {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] (Tt : E → E') :
    ∀ (m : ℕ) (A : Fin (m + 1) → E →L[ℂ] E) (A' : Fin (m + 1) → E' →L[ℂ] E') (K : Fin m → E →L[ℂ] E)
      (K' : Fin m → E' →L[ℂ] E'), (∀ i f, A' i (Tt f) = Tt (A i f)) → (∀ i f, K' i (Tt f) = Tt (K i f)) →
      ∀ f, chainComp m (fun _ => E') A' K' (Tt f) = Tt (chainComp m (fun _ => E) A K f)
  | 0, A, A', K, K', hA, _, f => hA 0 f
  | m + 1, A, A', K, K', hA, hK, f => by
    show A' 0 (K' 0 (chainComp m (fun _ => E') (fun i => A' i.succ) (fun i => K' i.succ) (Tt f))) =
      Tt (A 0 (K 0 (chainComp m (fun _ => E) (fun i => A i.succ) (fun i => K i.succ) f)))
    rw [chainComp_transport Tt m (fun i => A i.succ) (fun i => A' i.succ) (fun i => K i.succ)
      (fun i => K' i.succ) (fun i => hA i.succ) (fun i => hK i.succ) f, hK, hA]

/-- **The region of a tuple walk** is the union of the regions of its factors. -/
lemma tupleWalk_X {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    {hD : GridDirichlet S hM hR ΩD} {RW m : ℕ} (hm : 1 ≤ m) (w : Fin m → RWalk hD RW)
    (h : ∀ i j : Fin m, j.1 = i.1 + 1 → (w i).Linked (w j)) :
    (tupleWalk hm w h).X = ⋃ i, (w i).X := by
  unfold RWalk.X
  rw [tupleWalk_cubes]
  ext x
  simp only [Set.mem_iUnion, List.mem_flatten, List.mem_ofFn, exists_prop]
  constructor
  · rintro ⟨c, ⟨l, ⟨i, rfl⟩, hc⟩, hx⟩
    exact ⟨i, c, hc, hx⟩
  · rintro ⟨i, c, hc, hx⟩
    exact ⟨c, ⟨_, ⟨i, rfl⟩, hc⟩, hx⟩

/-- The cubes of a tuple walk are the cubes of its factors in their order. -/
lemma tupleWalk_image {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
    {hR' : 12 * T'.L ≤ T'.R} {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))}
    {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'} {n RW m : ℕ}
    {X : Set (Site (SequenceAverages.N0 T))} {τ : GridMap T T' n X} {hk : T'.k = T.k} (hm : 1 ≤ m)
    (w : Fin m → RWalk hD RW) (h : ∀ i j : Fin m, j.1 = i.1 + 1 → (w i).Linked (w j))
    (w' : Fin m → RWalk hD' RW) (h' : ∀ i j : Fin m, j.1 = i.1 + 1 → (w' i).Linked (w' j))
    (hw : ∀ i, WalkImage τ hk (w i) (w' i)) :
    WalkImage τ hk (tupleWalk hm w h) (tupleWalk hm w' h') := by
  unfold WalkImage
  rw [tupleWalk_cubes, tupleWalk_cubes, List.map_flatten, List.map_ofFn]
  congr 1
  exact List.ofFn_inj.2 (funext fun i => hw i)

/-- The region of a diagonal tuple is the union of the regions of its factors. -/
lemma pdgW0_X {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    {hD : GridDirichlet S hM hR ΩD} {RW m : ℕ} (hm : 1 ≤ m) {I : Fin m → Type} (ω : ∀ i, I i → RWalk hD RW)
    {Q : Type} (loc : ∀ i, I i → Option Q) (i₀ : Fin m) (g : I i₀ → Q) (ι : DiagIdx ω loc i₀ g) :
    (pdgW0 hm ω loc i₀ g ι).X = ⋃ i, (ω i (ι.1.1 i)).X :=
  tupleWalk_X hm _ _

section TransportC

variable {N n : ℕ} {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {X : Set (Site (SequenceAverages.N0 T))}
  {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))} {RW : ℕ}
  {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'}

/-- **`eq:walk-locality` for two families with corresponding cubes**: `FamTransport` (with the supports the regions of
the walks) whose bijection carries the cube `g(ι)` of every index to the cube `g'(e ι) = cq(g(ι))`. -/
def FamTransportC (τ : GridMap T T' n X) (hk : T'.k = T.k) {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁']
    [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] (T₁ : E₁ → E₁') (T₂ : E₂ → E₂')
    (𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)) {I I' : Type*} (ω : I → RWalk hD RW)
    (K : I → Quad T N → E₁ →L[ℂ] E₂) (ω' : I' → RWalk hD' RW) (K' : I' → Quad T' N → E₁' →L[ℂ] E₂')
    {Q Q' : Type*} (g : I → Q) (g' : I' → Q') (cq : Q → Q') : Prop :=
  ∃ e : {ι : I // (ω ι).X ⊆ X} ≃ {ι' : I' // (ω' ι').X ⊆ τ.map '' X},
    ∀ ι, (WalkImage τ hk (ω ι.1) (ω' (e ι).1) ∧
      ∀ (Φ : Quad T N) (Φ' : Quad T' N), WalkFamilies.Admissible hD RW 𝔔 (ω ι.1).X Φ →
        Φ'.EqOn (τ.transportQuad (ω ι.1).X Φ) (τ.map '' (ω ι.1).X) → ∀ f, K' (e ι).1 Φ' (T₁ f) = T₂ (K ι.1 Φ f)) ∧
      g' (e ι).1 = cq (g ι.1)

/-- A transport with corresponding cubes is a transport. -/
lemma FamTransportC.toFam {τ : GridMap T T' n X} {hk : T'.k = T.k} {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁']
    [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'}
    {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} {I I' : Type*} {ω : I → RWalk hD RW}
    {K : I → Quad T N → E₁ →L[ℂ] E₂} {ω' : I' → RWalk hD' RW} {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'}
    {Q Q' : Type*} {g : I → Q} {g' : I' → Q'} {cq : Q → Q'}
    (h : FamTransportC τ hk T₁ T₂ 𝔔 ω K ω' K' g g' cq) :
    FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω K ω' K' :=
  let ⟨e, he⟩ := h
  ⟨e, fun ι => (he ι).1⟩

end TransportC

section Diag

variable {N n : ℕ} {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {X : Set (Site (SequenceAverages.N0 T))}
  {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))} {RW : ℕ}
  {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'}
  {τ : GridMap T T' n X} {hk : T'.k = T.k}
  {Tt : (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) →
    (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)}
  {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}

/-- **The products along the diagonal tuples** (`prod_diag`: `pdgW0`, `pdgK0`) correspond when the factors, their
cubes (by a map `cq` of the cubes, injective on a set `Qg` which contains the cubes of the indices whose walks lie
in `X`) and the restrictions of the cubes correspond. -/
theorem FamTransport.diagC {m : ℕ} (hm : 1 ≤ m) {I I' : Fin m → Type} {ω : ∀ i, I i → RWalk hD RW}
    {K : ∀ i, I i → Quad T N → (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)}
    {ω' : ∀ i, I' i → RWalk hD' RW}
    {K' : ∀ i, I' i → Quad T' N → (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)}
    (h : ∀ i, FamTransport τ hk Tt Tt 𝔔 (fun w => w.X) (fun w => w.X) (ω i) (K i) (ω' i) (K' i))
    {Q Q' : Type} (loc : ∀ i, I i → Option Q) (loc' : ∀ i, I' i → Option Q') (i₀ : Fin m) (g : I i₀ → Q)
    (g' : I' i₀ → Q') (cq : Q → Q') (Qg : Set Q) (hcq : Set.InjOn cq Qg)
    (hlocG : ∀ i a q, (ω i a).X ⊆ X → loc i a = some q → q ∈ Qg) (hgG : ∀ a, (ω i₀ a).X ⊆ X → g a ∈ Qg)
    (hloc : ∀ i a a', (ω i a).X ⊆ X → WalkImage τ hk (ω i a) (ω' i a') → loc' i a' = (loc i a).map cq)
    (hg : ∀ a a', (ω i₀ a).X ⊆ X → WalkImage τ hk (ω i₀ a) (ω' i₀ a') → g' a' = cq (g a))
    (Yq : Q → Fin (m + 1) → Option (Set (Bp T))) (Yq' : Q' → Fin (m + 1) → Option (Set (Bp T')))
    (hY : ∀ a, (ω i₀ a).X ⊆ X → ∀ l f, restA (fun _ => restCLM T' N) (Yq' (cq (g a))) l (Tt f) =
      Tt (restA (fun _ => restCLM T N) (Yq (g a)) l f))
    (hl : ∀ i j : Fin m, j.1 = i.1 + 1 → ∀ a b a' b', (ω i a).X ⊆ X → (ω j b).X ⊆ X →
      (ω' i a').X ⊆ τ.map '' X → (ω' j b').X ⊆ τ.map '' X → WalkImage τ hk (ω i a) (ω' i a') →
      WalkImage τ hk (ω j b) (ω' j b') → ((ω i a).Linked (ω j b) ↔ (ω' i a').Linked (ω' j b'))) :
    FamTransportC τ hk Tt Tt 𝔔 (pdgW0 hm ω loc i₀ g) (pdgK0 Yq K) (pdgW0 hm ω' loc' i₀ g') (pdgK0 Yq' K')
      (fun ι => g (ι.1.1 i₀)) (fun ι => g' (ι.1.1 i₀)) cq := by
  choose e he using h
  have himg : ∀ i ι', WalkImage τ hk (ω i ((e i).symm ι').1) (ω' i ι'.1) := fun i ι' => by
    have := (he i ((e i).symm ι')).1; rwa [(e i).apply_symm_apply] at this
  -- the factors of a tuple in the region
  have hs : ∀ j : {j : DiagIdx ω loc i₀ g // (pdgW0 hm ω loc i₀ g j).X ⊆ X}, ∀ i, (ω i (j.1.1.1 i)).X ⊆ X :=
    fun j i x hx => j.2 (by rw [pdgW0_X]; exact Set.mem_iUnion.2 ⟨i, hx⟩)
  have hs' : ∀ j : {j : DiagIdx ω' loc' i₀ g' // (pdgW0 hm ω' loc' i₀ g' j).X ⊆ τ.map '' X},
      ∀ i, (ω' i (j.1.1.1 i)).X ⊆ τ.map '' X :=
    fun j i x hx => j.2 (by rw [pdgW0_X]; exact Set.mem_iUnion.2 ⟨i, hx⟩)
  -- the forward map
  let fwd : {j : DiagIdx ω loc i₀ g // (pdgW0 hm ω loc i₀ g j).X ⊆ X} →
      {j : DiagIdx ω' loc' i₀ g' // (pdgW0 hm ω' loc' i₀ g' j).X ⊆ τ.map '' X} := fun j =>
    ⟨⟨⟨fun i => (e i ⟨j.1.1.1 i, hs j i⟩).1, fun i k hik =>
        (hl i k hik _ _ _ _ (hs j i) (hs j k) (e i _).2 (e k _).2 (he i _).1 (he k _).1).1 (j.1.1.2 i k hik)⟩,
      fun i q' hq' => by
        rw [hloc i _ _ (hs j i) (he i _).1] at hq'
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hq'
        rw [j.1.2 i q hq]
        exact (hg _ _ (hs j i₀) (he i₀ _).1).symm⟩,
      (pdgW0_X hm ω' loc' i₀ g' _).subset.trans (Set.iUnion_subset fun i => (e i _).2)⟩
  -- the backward map
  let bwd : {j : DiagIdx ω' loc' i₀ g' // (pdgW0 hm ω' loc' i₀ g' j).X ⊆ τ.map '' X} →
      {j : DiagIdx ω loc i₀ g // (pdgW0 hm ω loc i₀ g j).X ⊆ X} := fun j =>
    ⟨⟨⟨fun i => ((e i).symm ⟨j.1.1.1 i, hs' j i⟩).1, fun i k hik =>
        (hl i k hik _ _ _ _ ((e i).symm _).2 ((e k).symm _).2 (hs' j i) (hs' j k) (himg i _) (himg k _)).2
          (j.1.1.2 i k hik)⟩,
      fun i q hq => by
        have h1 := hloc i _ _ ((e i).symm _).2 (himg i ⟨j.1.1.1 i, hs' j i⟩)
        rw [hq] at h1
        have h2 := j.1.2 i (cq q) h1
        rw [hg _ _ ((e i₀).symm _).2 (himg i₀ ⟨j.1.1.1 i₀, hs' j i₀⟩)] at h2
        exact hcq (hlocG i _ q ((e i).symm _).2 hq) (hgG _ ((e i₀).symm _).2) h2⟩,
      (pdgW0_X hm ω loc i₀ g _).subset.trans (Set.iUnion_subset fun i => ((e i).symm _).2)⟩
  have hfb : ∀ j, bwd (fwd j) = j := fun j => by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    funext i
    show ((e i).symm (e i ⟨j.1.1.1 i, hs j i⟩)).1 = j.1.1.1 i
    rw [(e i).symm_apply_apply]
  have hbf : ∀ j, fwd (bwd j) = j := fun j => by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    funext i
    show (e i ((e i).symm ⟨j.1.1.1 i, hs' j i⟩)).1 = j.1.1.1 i
    rw [(e i).apply_symm_apply]
  refine ⟨⟨fwd, bwd, hfb, hbf⟩, fun j => ⟨⟨?_, fun Φ Φ' hΦ hE f => ?_⟩, ?_⟩⟩
  · -- the tuple walks are images
    exact tupleWalk_image hm _ _ _ _ fun i => (he i ⟨j.1.1.1 i, hs j i⟩).1
  · -- the operator identity, factor by factor
    have hXW : (pdgW0 hm ω loc i₀ g j.1).X = ⋃ i, (ω i (j.1.1.1 i)).X := pdgW0_X hm ω loc i₀ g j.1
    have hsub : ∀ i, (ω i (j.1.1.1 i)).X ⊆ (pdgW0 hm ω loc i₀ g j.1).X := fun i =>
      hXW ▸ Set.subset_iUnion (fun i => (ω i (j.1.1.1 i)).X) i
    have hEi : ∀ i, Φ'.EqOn (τ.transportQuad (ω i (j.1.1.1 i)).X Φ) (τ.map '' (ω i (j.1.1.1 i)).X) := fun i =>
      Quad.EqOn.trans' (hE.mono (Set.image_mono (hsub i))) (τ.transportQuad_eqOn (hsub i) (hs j i) Φ)
    have hgj : g' (e i₀ ⟨j.1.1.1 i₀, hs j i₀⟩).1 = cq (g (j.1.1.1 i₀)) := hg _ _ (hs j i₀) (he i₀ _).1
    have hA : ∀ l f, restA (fun _ => restCLM T' N) (Yq' (g' (e i₀ ⟨j.1.1.1 i₀, hs j i₀⟩).1)) l (Tt f) =
        Tt (restA (fun _ => restCLM T N) (Yq (g (j.1.1.1 i₀))) l f) := by
      rw [hgj]; exact hY _ (hs j i₀)
    exact chainComp_transport Tt m _ _ _ _ hA
      (fun i f => (he i ⟨j.1.1.1 i, hs j i⟩).2 Φ Φ' (hΦ.mono (hsub i)) (hEi i) f) f
  · -- the cubes of the factor `i₀`
    exact hg _ _ (hs j i₀) (he i₀ _).1

end Diag

/-- An element of each of the two index sets of `attachG`, as a dependent function over `Fin 2`. -/
def attEl {IP Q : Type} (a : IP) (q : Q) : ∀ i : Fin 2, I2 IP Q i :=
  fun i => Fin.cases (motive := fun i => I2 IP Q i) a
    (fun j => Fin.cases (motive := fun j : Fin 1 => I2 IP Q j.succ) q (fun l => l.elim0) j) i

/-- The region of a walk of `attachG` is the union of the regions of its two factors. -/
lemma attW_X {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q IP : Type} (ωP : IP → RWalk hD RW) (gP : IP → Q)
    (ωG : Q → RWalk hD RW) (ι : AttIdx ωP gP ωG) :
    (attW ωP gP ωG ι).X = (ωP (ι.1.1 0)).X ∪ (ωG (ι.1.1 1)).X := by
  rw [show (attW ωP gP ωG ι).X = ⋃ i, (att2 ωP ωG i (ι.1.1 i)).X from tupleWalk_X _ _ _]
  ext x
  simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_two]
  rfl

/-- Two indices of `attachG` with the same components are equal. -/
lemma attIdx_ext {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q IP : Type} {ωP : IP → RWalk hD RW} {gP : IP → Q}
    {ωG : Q → RWalk hD RW} {ι ι' : AttIdx ωP gP ωG} (h0 : ι.1.1 0 = ι'.1.1 0) (h1 : ι.1.1 1 = ι'.1.1 1) :
    ι = ι' := by
  apply Subtype.ext; apply Subtype.ext
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- **An index of `attachG`** from a linked pair `(ι, □)` with `g_P(ι) = □`. -/
def attMk {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q IP : Type} (ωP : IP → RWalk hD RW) (gP : IP → Q)
    (ωG : Q → RWalk hD RW) (a : IP) (q : Q) (hlk : (ωP a).Linked (ωG q)) (hg : gP a = q) : AttIdx ωP gP ωG :=
  ⟨⟨attEl a q, fun i k hik => by
      fin_cases i <;> fin_cases k <;> simp at hik
      exact hlk⟩, fun i q₁ hq₁ => by
      fin_cases i
      · exact (Option.some_injective _ hq₁).symm.trans hg
      · exact (Option.some_injective _ hq₁).symm⟩

section Att

variable {N n : ℕ} {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {X : Set (Site (SequenceAverages.N0 T))}
  {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))} {RW : ℕ}
  {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'}
  {τ : GridMap T T' n X} {hk : T'.k = T.k}
  {Tf : Form1 N (SequenceAverages.N0 T) → Form1 N (SequenceAverages.N0 T')}
  {Tt : (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) →
    (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)}
  {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}

/-- **The family of `attachG`**: the products `K_P(ι)K_G(□)` along the linked pairs with `g_P(ι) = □` correspond when
the two families correspond and their cubes correspond (by a map `cq` of the cubes, injective on a set `Qg` which
contains the cubes of the indices whose walks lie in `X`). -/
theorem FamTransport.att {Q Q' IP IP' : Type} {ωP : IP → RWalk hD RW} {gP : IP → Q} {ωG : Q → RWalk hD RW}
    {ωP' : IP' → RWalk hD' RW} {gP' : IP' → Q'} {ωG' : Q' → RWalk hD' RW}
    {KP : IP → Quad T N → (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)}
    {KG : Q → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ]
      (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)}
    {KP' : IP' → Quad T' N → (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)}
    {KG' : Q' → Quad T' N → Form1 N (SequenceAverages.N0 T') →L[ℂ]
      (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)}
    {cq : Q → Q'} (hP : FamTransportC τ hk Tt Tt 𝔔 ωP KP ωP' KP' gP gP' cq)
    (hG : FamTransport τ hk Tf Tt 𝔔 (fun w => w.X) (fun w => w.X) ωG KG ωG' KG')
    (Qg : Set Q) (hcq : Set.InjOn cq Qg) (hgPG : ∀ a, (ωP a).X ⊆ X → gP a ∈ Qg)
    (hqGG : ∀ q, (ωG q).X ⊆ X → q ∈ Qg)
    (hqG : ∀ q q', (ωG q).X ⊆ X → WalkImage τ hk (ωG q) (ωG' q') → q' = cq q)
    (hl : ∀ a q a' q', (ωP a).X ⊆ X → (ωG q).X ⊆ X → (ωP' a').X ⊆ τ.map '' X → (ωG' q').X ⊆ τ.map '' X →
      WalkImage τ hk (ωP a) (ωP' a') → WalkImage τ hk (ωG q) (ωG' q') →
      ((ωP a).Linked (ωG q) ↔ (ωP' a').Linked (ωG' q'))) :
    FamTransport τ hk Tf Tt 𝔔 (fun w => w.X) (fun w => w.X) (attW ωP gP ωG) (attK KP KG) (attW ωP' gP' ωG')
      (attK KP' KG') := by
  obtain ⟨eP, heP⟩ := hP
  obtain ⟨eG, heG⟩ := hG
  have himgP : ∀ ι', WalkImage τ hk (ωP (eP.symm ι').1) (ωP' ι'.1) := fun ι' => by
    have := (heP (eP.symm ι')).1.1; rwa [eP.apply_symm_apply] at this
  have hgPs : ∀ ι', gP' ι'.1 = cq (gP (eP.symm ι').1) := fun ι' => by
    have := (heP (eP.symm ι')).2; rwa [eP.apply_symm_apply] at this
  have himgG : ∀ ι', WalkImage τ hk (ωG (eG.symm ι').1) (ωG' ι'.1) := fun ι' => by
    have := (heG (eG.symm ι')).1; rwa [eG.apply_symm_apply] at this
  -- the two factors of a pair in the region
  have hs : ∀ j : {j : AttIdx ωP gP ωG // (attW ωP gP ωG j).X ⊆ X},
      (ωP (j.1.1.1 0)).X ⊆ X ∧ (ωG (j.1.1.1 1)).X ⊆ X := fun j => by
    have h := j.2
    rw [attW_X] at h
    exact ⟨fun x hx => h (Or.inl hx), fun x hx => h (Or.inr hx)⟩
  have hs' : ∀ j : {j : AttIdx ωP' gP' ωG' // (attW ωP' gP' ωG' j).X ⊆ τ.map '' X},
      (ωP' (j.1.1.1 0)).X ⊆ τ.map '' X ∧ (ωG' (j.1.1.1 1)).X ⊆ τ.map '' X := fun j => by
    have h := j.2
    rw [attW_X] at h
    exact ⟨fun x hx => h (Or.inl hx), fun x hx => h (Or.inr hx)⟩
  -- the diagonal condition: the cube of the first factor is the second factor
  have hdiag : ∀ ι : AttIdx ωP gP ωG, gP (ι.1.1 0) = (ι.1.1 1 : Q) := fun ι => ι.2 0 _ rfl
  have hdiag' : ∀ ι : AttIdx ωP' gP' ωG', gP' (ι.1.1 0) = (ι.1.1 1 : Q') := fun ι => ι.2 0 _ rfl
  -- the forward and backward maps
  let fwd : {j : AttIdx ωP gP ωG // (attW ωP gP ωG j).X ⊆ X} →
      {j : AttIdx ωP' gP' ωG' // (attW ωP' gP' ωG' j).X ⊆ τ.map '' X} := fun j =>
    ⟨attMk ωP' gP' ωG' (eP ⟨j.1.1.1 0, (hs j).1⟩).1 (eG ⟨j.1.1.1 1, (hs j).2⟩).1
      ((hl _ _ _ _ (hs j).1 (hs j).2 (eP _).2 (eG _).2 (heP _).1.1 (heG _).1).1 (j.1.1.2 0 1 rfl))
      ((heP ⟨j.1.1.1 0, (hs j).1⟩).2.trans ((congrArg cq (hdiag j.1)).trans
        (hqG _ _ (hs j).2 (heG ⟨j.1.1.1 1, (hs j).2⟩).1).symm)),
      (attW_X ωP' gP' ωG' _).subset.trans (Set.union_subset (eP _).2 (eG _).2)⟩
  let bwd : {j : AttIdx ωP' gP' ωG' // (attW ωP' gP' ωG' j).X ⊆ τ.map '' X} →
      {j : AttIdx ωP gP ωG // (attW ωP gP ωG j).X ⊆ X} := fun j =>
    ⟨attMk ωP gP ωG (eP.symm ⟨j.1.1.1 0, (hs' j).1⟩).1 (eG.symm ⟨j.1.1.1 1, (hs' j).2⟩).1
      ((hl _ _ _ _ (eP.symm _).2 (eG.symm _).2 (hs' j).1 (hs' j).2 (himgP _) (himgG _)).2 (j.1.1.2 0 1 rfl))
      (hcq (hgPG _ (eP.symm _).2) (hqGG _ (eG.symm _).2) ((hgPs ⟨j.1.1.1 0, (hs' j).1⟩).symm.trans ((hdiag' j.1).trans
        (hqG _ _ (eG.symm _).2 (himgG ⟨j.1.1.1 1, (hs' j).2⟩))))),
      (attW_X ωP gP ωG _).subset.trans (Set.union_subset (eP.symm _).2 (eG.symm _).2)⟩
  have hfb : ∀ j, bwd (fwd j) = j := fun j => by
    apply Subtype.ext
    apply attIdx_ext
    · show (eP.symm (eP ⟨j.1.1.1 0, (hs j).1⟩)).1 = j.1.1.1 0
      rw [eP.symm_apply_apply]
    · show (eG.symm (eG ⟨j.1.1.1 1, (hs j).2⟩)).1 = j.1.1.1 1
      rw [eG.symm_apply_apply]
  have hbf : ∀ j, fwd (bwd j) = j := fun j => by
    apply Subtype.ext
    apply attIdx_ext
    · show (eP (eP.symm ⟨j.1.1.1 0, (hs' j).1⟩)).1 = j.1.1.1 0
      rw [eP.apply_symm_apply]
    · show (eG (eG.symm ⟨j.1.1.1 1, (hs' j).2⟩)).1 = j.1.1.1 1
      rw [eG.apply_symm_apply]
  refine ⟨⟨fwd, bwd, hfb, hbf⟩, fun j => ⟨?_, fun Φ Φ' hΦ hE f => ?_⟩⟩
  · -- the walks of the pairs are images
    refine tupleWalk_image _ _ _ _ _ fun i => ?_
    fin_cases i
    · exact (heP ⟨j.1.1.1 0, (hs j).1⟩).1.1
    · exact (heG ⟨j.1.1.1 1, (hs j).2⟩).1
  · -- the operator identity
    have hXW := attW_X ωP gP ωG j.1
    have hsub0 : (ωP (j.1.1.1 0)).X ⊆ (attW ωP gP ωG j.1).X := hXW ▸ Set.subset_union_left
    have hsub1 : (ωG (j.1.1.1 1)).X ⊆ (attW ωP gP ωG j.1).X := hXW ▸ Set.subset_union_right
    have hE0 : Φ'.EqOn (τ.transportQuad (ωP (j.1.1.1 0)).X Φ) (τ.map '' (ωP (j.1.1.1 0)).X) :=
      Quad.EqOn.trans' (hE.mono (Set.image_mono hsub0)) (τ.transportQuad_eqOn hsub0 (hs j).1 Φ)
    have hE1 : Φ'.EqOn (τ.transportQuad (ωG (j.1.1.1 1)).X Φ) (τ.map '' (ωG (j.1.1.1 1)).X) :=
      Quad.EqOn.trans' (hE.mono (Set.image_mono hsub1)) (τ.transportQuad_eqOn hsub1 (hs j).2 Φ)
    show KP' (eP ⟨j.1.1.1 0, (hs j).1⟩).1 Φ' (KG' (eG ⟨j.1.1.1 1, (hs j).2⟩).1 Φ' (Tf f)) =
      Tt (KP (j.1.1.1 0) Φ (KG (j.1.1.1 1) Φ f))
    rw [(heG ⟨j.1.1.1 1, (hs j).2⟩).2 Φ Φ' (hΦ.mono hsub1) hE1, (heP ⟨j.1.1.1 0, (hs j).1⟩).1.2 Φ Φ'
      (hΦ.mono hsub0) hE0]

/-- **The family of `prod_diag_G`**: the diagonal products followed by the family `𝒢_□` of their cube correspond when
the factors, their cubes, the restrictions and the families `𝒢_□` correspond. -/
theorem FamTransport.pdg {m : ℕ} (hm : 1 ≤ m) {I I' : Fin m → Type} {ω : ∀ i, I i → RWalk hD RW}
    {K : ∀ i, I i → Quad T N → (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)}
    {ω' : ∀ i, I' i → RWalk hD' RW}
    {K' : ∀ i, I' i → Quad T' N → (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)}
    (h : ∀ i, FamTransport τ hk Tt Tt 𝔔 (fun w => w.X) (fun w => w.X) (ω i) (K i) (ω' i) (K' i))
    {Q Q' : Type} (loc : ∀ i, I i → Option Q) (loc' : ∀ i, I' i → Option Q') (i₀ : Fin m) (g : I i₀ → Q)
    (g' : I' i₀ → Q') (cq : Q → Q') (Qg : Set Q) (hcq : Set.InjOn cq Qg)
    (hlocG : ∀ i a q, (ω i a).X ⊆ X → loc i a = some q → q ∈ Qg) (hgG : ∀ a, (ω i₀ a).X ⊆ X → g a ∈ Qg)
    (hloc : ∀ i a a', (ω i a).X ⊆ X → WalkImage τ hk (ω i a) (ω' i a') → loc' i a' = (loc i a).map cq)
    (hg : ∀ a a', (ω i₀ a).X ⊆ X → WalkImage τ hk (ω i₀ a) (ω' i₀ a') → g' a' = cq (g a))
    (Yq : Q → Fin (m + 1) → Option (Set (Bp T))) (Yq' : Q' → Fin (m + 1) → Option (Set (Bp T')))
    (hY : ∀ a, (ω i₀ a).X ⊆ X → ∀ l f, restA (fun _ => restCLM T' N) (Yq' (cq (g a))) l (Tt f) =
      Tt (restA (fun _ => restCLM T N) (Yq (g a)) l f))
    (hl : ∀ i j : Fin m, j.1 = i.1 + 1 → ∀ a b a' b', (ω i a).X ⊆ X → (ω j b).X ⊆ X →
      (ω' i a').X ⊆ τ.map '' X → (ω' j b').X ⊆ τ.map '' X → WalkImage τ hk (ω i a) (ω' i a') →
      WalkImage τ hk (ω j b) (ω' j b') → ((ω i a).Linked (ω j b) ↔ (ω' i a').Linked (ω' j b')))
    {ωZ : Q → RWalk hD RW} {ωZ' : Q' → RWalk hD' RW}
    {KZ : Q → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ]
      (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)}
    {KZ' : Q' → Quad T' N → Form1 N (SequenceAverages.N0 T') →L[ℂ]
      (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)}
    (hZ : FamTransport τ hk Tf Tt 𝔔 (fun w => w.X) (fun w => w.X) ωZ KZ ωZ' KZ')
    (hqZG : ∀ q, (ωZ q).X ⊆ X → q ∈ Qg)
    (hqZ : ∀ q q', (ωZ q).X ⊆ X → WalkImage τ hk (ωZ q) (ωZ' q') → q' = cq q)
    (hlZ : ∀ a q a' q', (pdgW0 hm ω loc i₀ g a).X ⊆ X → (ωZ q).X ⊆ X →
      (pdgW0 hm ω' loc' i₀ g' a').X ⊆ τ.map '' X → (ωZ' q').X ⊆ τ.map '' X →
      WalkImage τ hk (pdgW0 hm ω loc i₀ g a) (pdgW0 hm ω' loc' i₀ g' a') → WalkImage τ hk (ωZ q) (ωZ' q') →
      ((pdgW0 hm ω loc i₀ g a).Linked (ωZ q) ↔ (pdgW0 hm ω' loc' i₀ g' a').Linked (ωZ' q'))) :
    FamTransport τ hk Tf Tt 𝔔 (fun w => w.X) (fun w => w.X) (pdgW hm ω loc i₀ g ωZ) (pdgK Yq K KZ)
      (pdgW hm ω' loc' i₀ g' ωZ') (pdgK Yq' K' KZ') :=
  FamTransport.att (FamTransport.diagC hm h loc loc' i₀ g g' cq Qg hcq hlocG hgG hloc hg Yq Yq' hY hl) hZ Qg hcq
    (fun a ha => hgG _ ((Set.subset_iUnion (fun i => (ω i (a.1.1 i)).X) i₀).trans
      ((pdgW0_X hm ω loc i₀ g a).symm.subset.trans ha))) hqZG hqZ hlZ

end Att

end GridMaps
end CoreLean
