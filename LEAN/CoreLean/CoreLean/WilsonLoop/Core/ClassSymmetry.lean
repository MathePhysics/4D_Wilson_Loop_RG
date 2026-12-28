module

public import CoreLean.LAStepCut
public import CoreLean.StepSymMap
public import CoreLean.WilsonLoop.Core.CreatedTermsCorr
public import CoreLean.WilsonLoop.Core.PairClass

@[expose] public section

/-!
# The Symmetries of the Open Classes of Pairs

The translations and coordinate permutations which preserve the grid of the cubes of the scale `n + 1` preserve the domains of the smaller scales. So the classes
of the recursion `pairClass` are carried by them, if the sets `𝒟_m` are, on the domains which are contained in a set `X₀`: without a translation `X₀` is the
torus, and with one it is a set which fits in half the torus.

## Main Statements

* `gridLatSym`: a symmetry of the lattice of the cubes as a symmetry of the lattice; `keepsDomains_gridLatSym`.
* `CarriedOn`: a family of sets of pairs is carried by a symmetry; `CarriedOn.moveArgs`, `carriedOn_pairClass`.
* `argsSymmetric_of_carriedOn`: **the condition of a step on the arguments of its old terms**.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedUnit RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex WalkFamilies WalkLocal GridMaps

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-! ### The symmetries of the lattice of the cubes -/

/-- The composition of two symmetries of the lattice. -/
def latSymComp (g g' : LatSym S) : LatSym S where
  σ := g'.σ.trans g.σ
  e := g'.e.trans g.e
  E := g.E ∘ g'.E
  E_inj := g.E_inj.comp g'.E_inj
  ef := fun x => (g.ef (g'.e x)).trans (congrArg g.E (g'.ef x))
  e_ofs := fun x w => (congrArg g.e (g'.e_ofs x w)).trans (g.e_ofs _ _)

/-- **The symmetry preserves the domains** of the scales up to `n`. -/
structure KeepsDomains (g : LatSym S) (n : ℕ) : Prop where
  surj : Function.Surjective g.E
  map : ∀ j ≤ n, ∀ X, IsLocDomain S j X → IsLocDomain S j (g.E '' X)
  comap : ∀ j ≤ n, ∀ X, IsLocDomain S j (g.E '' X) → IsLocDomain S j X

theorem KeepsDomains.mono {g : LatSym S} {n n' : ℕ} (h : KeepsDomains g n) (hn : n' ≤ n) : KeepsDomains g n' :=
  ⟨h.surj, fun j hj => h.map j (hj.trans hn), fun j hj => h.comap j (hj.trans hn)⟩

theorem KeepsDomains.comp {g g' : LatSym S} {n : ℕ} (h : KeepsDomains g n) (h' : KeepsDomains g' n) : KeepsDomains (latSymComp g g') n where
  surj := h.surj.comp h'.surj
  map := fun j hj X hX => by
    show IsLocDomain S j ((g.E ∘ g'.E) '' X)
    rw [image_comp]; exact h.map j hj _ (h'.map j hj _ hX)
  comap := fun j hj X hX => by
    have h1 : IsLocDomain S j ((g.E ∘ g'.E) '' X) := hX
    rw [image_comp] at h1
    exact h'.comap j hj _ (h.comap j hj _ h1)

omit [NeZero N] in
theorem inLat_of_le {L a b : ℕ} {m : ℕ} (h : a ≤ b) {t : Site m} (ht : Blocks.InLat L b t) : Blocks.InLat L a t := fun ν =>
  RetainedSmallField.isMul_of_dvd (pow_dvd_pow L h) (ht ν)

theorem keepsDomains_transSym {n : ℕ} {t : Fine} (ht : Blocks.InLat S.L (S.mM + n) t) : KeepsDomains (transSym S t) n where
  surj := fun y => ⟨y - S.ef t, sub_add_cancel y _⟩
  map := fun j hj X hX => isLocDomain_trans (inLat_of_le (Nat.add_le_add_left hj _) ht) hX
  comap := fun j hj X hX => by
    have h1 := isLocDomain_trans (t := -t) (inLat_of_le (Nat.add_le_add_left hj _) fun ν => by
      obtain ⟨r, hr⟩ := ht ν
      exact ⟨-r, by rw [Pi.neg_apply, hr]; push_cast; ring⟩) hX
    have e0 : S.ef t + S.ef (-t) = 0 := by
      have h2 := SFBounds.ef_add S t (-t)
      rw [add_neg_cancel] at h2
      have h3 := SFBounds.ef_add S (0 : Fine) 0
      rw [add_zero] at h3
      rw [← h2]; exact left_eq_add.1 h3
    have e : (fun z => z + S.ef (-t)) '' ((transSym S t).E '' X) = X := by
      rw [image_image]
      refine (image_congr fun z _ => ?_).trans (image_id' X)
      show z + S.ef t + S.ef (-t) = z
      rw [add_assoc, e0, add_zero]
    exact e ▸ h1

theorem keepsDomains_permSym {n : ℕ} (P : SignedPerm) (hP : ∀ μ, P.neg μ = false) : KeepsDomains (permSym S P hP) n where
  surj := fun y => ⟨fun μ => y (P.σ μ), funext fun ν =>
    (applyT_pos P hP (fun μ => y (P.σ μ)) ν).trans (congrArg y (P.σ.apply_symm_apply ν))⟩
  map := fun j _ X hX => isLocDomain_perm P hP hX
  comap := fun j _ X hX => by
    have h1 := isLocDomain_perm ⟨P.σ.symm, fun _ => false⟩ (fun _ => rfl) hX
    have e : (⟨P.σ.symm, fun _ => false⟩ : SignedPerm).applyT '' ((permSym S P hP).E '' X) = X := by
      rw [image_image]
      refine (image_congr fun z _ => funext fun ν => ?_).trans (image_id' X)
      rw [applyT_pos _ fun _ => rfl]
      show P.applyT z (P.σ.symm.symm ν) = z ν
      rw [applyT_pos P hP, Equiv.symm_symm, Equiv.symm_apply_apply]
    exact e ▸ h1

/-- **A symmetry of the lattice of the cubes without reflections**, as a symmetry of the lattice. -/
def gridLatSym {n : ℕ} (hn : n ≤ S.k) (h : LatticeSymm (stepGrid S hn).num) : LatSym S :=
  latSymComp (transSym S ((stepGrid S hn).centre h.shift)) (permSym S ⟨h.perm, fun _ => false⟩ fun _ => rfl)

theorem gridLatSym_e {n : ℕ} (hn : n ≤ S.k) {h : LatticeSymm (stepGrid S hn).num} (hs : ∀ μ, h.sign μ = true) (x : Fine) :
    (gridLatSym hn h).e x = ((stepGrid S hn).liftSymm h).site x := funext fun ν => by
  show (⟨h.perm, fun _ => false⟩ : SignedPerm).apply x ν + (stepGrid S hn).centre h.shift ν = (if h.sign (h.perm.symm ν) then (1 : ZMod _) else -1) * x (h.perm.symm ν) + _
  rw [hs, ite_eq_left rfl, one_mul, apply_pos _ fun _ => rfl]
  rfl

theorem latSym_ext {g g' : LatSym S} (h1 : g.σ = g'.σ) (h2 : ∀ x, g.e x = g'.e x) (h3 : ∀ z, g.E z = g'.E z) : g = g' := by
  obtain ⟨σ, e, E, _, _, _⟩ := g
  obtain ⟨σ', e', E', _, _, _⟩ := g'
  obtain rfl : σ = σ' := h1
  obtain rfl : e = e' := Equiv.ext h2
  obtain rfl : E = E' := funext h3
  rfl

/-- A symmetry of the grid without a permutation is a translation. -/
theorem gridLatSym_of_perm {n : ℕ} (hn : n ≤ S.k) {h : LatticeSymm (stepGrid S hn).num} (hp : h.perm = 1) :
    gridLatSym hn h = transSym S ((stepGrid S hn).centre h.shift) :=
  latSym_ext (by change h.perm.trans (1 : Equiv.Perm (Fin 4)) = 1; rw [hp]; rfl)
    (fun x => congrArg (· + (stepGrid S hn).centre h.shift) (funext fun ν => (apply_pos ⟨h.perm, fun _ => false⟩ (fun _ => rfl) x ν).trans (by
      change x (h.perm.symm ν) = x ν
      rw [hp]
      rfl)))
    fun z => congrArg (· + S.ef ((stepGrid S hn).centre h.shift)) (funext fun ν => (applyT_pos ⟨h.perm, fun _ => false⟩ (fun _ => rfl) z ν).trans (by
      change z (h.perm.symm ν) = z ν
      rw [hp]
      rfl))

/-- A symmetry of the grid without a translation is a permutation of the coordinates. -/
theorem gridLatSym_of_shift {n : ℕ} (hn : n ≤ S.k) {h : LatticeSymm (stepGrid S hn).num} (h0 : h.shift = 0) :
    gridLatSym hn h = permSym S ⟨h.perm, fun _ => false⟩ fun _ => rfl := by
  have hc : (stepGrid S hn).centre h.shift = 0 := by rw [h0]; exact funext fun _ => blockCtr_zero
  have he : S.ef 0 = 0 := by
    have h1 := SFBounds.ef_add S 0 0
    rw [add_zero] at h1
    exact left_eq_add.1 h1
  refine latSym_ext rfl (fun x => ?_) fun z => ?_
  · change SignedPerm.apply ⟨h.perm, fun _ => false⟩ x + (stepGrid S hn).centre h.shift = SignedPerm.apply ⟨h.perm, fun _ => false⟩ x
    rw [hc, add_zero]
  · change SignedPerm.applyT ⟨h.perm, fun _ => false⟩ z + S.ef ((stepGrid S hn).centre h.shift) = SignedPerm.applyT ⟨h.perm, fun _ => false⟩ z
    rw [hc, he, add_zero]

theorem keepsDomains_gridLatSym {n : ℕ} (hn : n ≤ S.k) (h : LatticeSymm (stepGrid S hn).num) : KeepsDomains (gridLatSym hn h) n :=
  (keepsDomains_transSym (CubeGrid.inLat_centre rfl h.shift)).comp (keepsDomains_permSym _ _)

/-- The image of a union of cubes under an isometry which maps the centres of cubes to centres of cubes. -/
theorem image_gset_of {n : ℕ} {E : Torus → Torus} (hE : Function.Surjective E) (hd : ∀ z w, dist (E z) (E w) = dist z w)
    {φ : (scaleGrid S n).Idx → (scaleGrid S n).Idx} (hc : ∀ c, E (gctr S n c) = gctr S n (φ c)) (Z : Finset (scaleGrid S n).Idx) :
    E '' gset S n Z = gset S n (Z.image φ) := by
  have hcell : ∀ c y, E y ∈ cell (gridSide S (S.L ^ S.mM) n) (gctr S n (φ c)) ↔ y ∈ cell (gridSide S (S.L ^ S.mM) n) (gctr S n c) := fun c y => by
    rw [← hc]
    show dist _ _ ≤ _ ↔ dist _ _ ≤ _
    rw [hd]
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨c, hcZ, hyc⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion₂.2 ⟨φ c, Finset.mem_image_of_mem φ hcZ, (hcell c y).2 hyc⟩
  · intro hy
    obtain ⟨y, rfl⟩ := hE y
    obtain ⟨c', hc', hyc⟩ := mem_iUnion₂.1 hy
    obtain ⟨c, hcZ, rfl⟩ := Finset.mem_image.1 hc'
    exact ⟨y, mem_iUnion₂.2 ⟨c, hcZ, (hcell c y).1 hyc⟩, rfl⟩

/-- The image of the centre of a cube is the centre of the image of the cube. -/
theorem gridLatSym_gctr {n : ℕ} (hn : n ≤ S.k) {h : LatticeSymm (stepGrid S hn).num} (hs : ∀ μ, h.sign μ = true) (c : (scaleGrid S n).Idx) :
    (gridLatSym hn h).E (gctr S n c) = gctr S n (h.site c) := by
  have h1 : gctr S n c = S.ef ((stepGrid S hn).centre c) := (ef_refSite S n c).symm.trans (congrArg S.ef (centre_eq_refSite S hn c).symm)
  have h2 : S.ef ((stepGrid S hn).centre (h.site c)) = gctr S n (h.site c) := (congrArg S.ef (centre_eq_refSite S hn (h.site c))).trans (ef_refSite S n (h.site c))
  refine (congrArg _ h1).trans (((gridLatSym hn h).ef _).symm.trans (Eq.trans (congrArg S.ef ?_) h2))
  exact (gridLatSym_e hn hs _).trans (CubeGrid.centre_site h c).symm

theorem dist_gridLatSym {n : ℕ} (hn : n ≤ S.k) (h : LatticeSymm (stepGrid S hn).num) (z w : Torus) :
    dist ((gridLatSym hn h).E z) ((gridLatSym hn h).E w) = dist z w :=
  (dist_add_right ((⟨h.perm, fun _ => false⟩ : SignedPerm).applyT z) ((⟨h.perm, fun _ => false⟩ : SignedPerm).applyT w)
    (S.ef ((stepGrid S hn).centre h.shift))).trans (dist_applyT ⟨h.perm, fun _ => false⟩ (fun _ => rfl) z w)

/-- **The image of a union of cubes** is the union of the images of the cubes. -/
theorem image_gset {n : ℕ} (hn : n ≤ S.k) {h : LatticeSymm (stepGrid S hn).num} (hs : ∀ μ, h.sign μ = true) (Z : Finset (scaleGrid S n).Idx) :
    (gridLatSym hn h).E '' gset S n Z = gset S n (Z.image h.site) :=
  image_gset_of (keepsDomains_gridLatSym hn h).surj (dist_gridLatSym hn h) (gridLatSym_gctr hn hs) Z

/-! ### The classes -/

/-- **The sets of pairs of the scale `j` are carried by the symmetry**, on the domains in `X₀`. -/
def CarriedOn (g : LatSym S) (X₀ : Set Torus) (j : ℕ) (𝒪 : RealPairSets S N) : Prop :=
  ∀ X ⊆ X₀, IsLocDomain S j X → ∀ q U, (q, U) ∈ 𝒪 X → (g.pair q, g.real U) ∈ 𝒪 (g.E '' X)

/-- **The fields of a move are carried back.** -/
theorem isMoveField_comap {hG : G.LieInput} {Q : PairSetting hG S} (g : LatSym S) {n j : ℕ} {X₀ : Set Fine} (τ : GridMap S S n X₀) (hσ : τ.σ = g.σ)
    (hτ : ∀ x, τ.map x = g.e x) {X : Set Torus} (hX₀ : fineSet S X ⊆ X₀) (hX : IsLocDomain S j X) (hX' : IsLocDomain S j (g.E '' X))
    (hN : 7 ≤ SequenceAverages.N0 S) (hNj : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S) {U : SupportedConfig S (fineSet S X) N} {h : ℝ}
    {A : Form1 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    (hA : IsMoveField Q j (g.E '' X) (supportedConfigValue S (fineSet S (g.E '' X)) (g.real U)) h (g.cfg A) fun y => ψ (g.e.symm y)) :
    IsMoveField Q j X (supportedConfigValue S (fineSet S X) U) h A ψ where
  form_mem := fun μ x => by have h1 := hA.form_mem (g.σ μ) (g.e x); rwa [g.cfg_apply] at h1
  fun_mem := fun x => by have h1 := hA.fun_mem (g.e x); rwa [Equiv.symm_apply_apply] at h1
  form := (g.fieldBounds_iff τ hσ hτ hX₀ hX.isCubeUnion hN hNj (g.value_real U) hX'.isCubeUnion (g.image_fine τ hτ)).1 hA.form
  fun_sup := by have h1 := hA.fun_sup; rwa [g.sup0 τ hτ] at h1
  fun_holder := by have h1 := hA.fun_holder; rwa [g.holder0 τ hσ hτ hX₀ hX.isCubeUnion hX'.isCubeUnion hN hNj (g.value_real U)] at h1

/-- **The pairs all whose moves lie in a class are carried**, if the class is. -/
theorem CarriedOn.moveArgs {hG : G.LieInput} {Q : PairSetting hG S} {g : LatSym S} {n j : ℕ} {W : Set Fine} (τ : GridMap S S n W) (hσ : τ.σ = g.σ)
    (hτ : ∀ x, τ.map x = g.e x) {X₀ : Set Torus} (hX₀ : fineSet S X₀ ⊆ W) (hg : KeepsDomains g n) (hj : j ≤ n) (hN : 7 ≤ SequenceAverages.N0 S)
    (hNj : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S) {h : ℝ} {𝒪 : RealPairSets S N} (h𝒪 : CarriedOn g X₀ j 𝒪) : CarriedOn g X₀ j (WilsonLoop.moveArgs Q j h 𝒪) := by
  intro X hXX hX q U hq A' ψ' hA
  obtain ⟨A, rfl⟩ : ∃ A, g.cfg A = A' := ⟨fun μ x => A' (g.σ μ) (g.e x), funext fun μ => funext fun x => by
    show A' (g.σ (g.σ.symm μ)) (g.e (g.e.symm x)) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ : Form0 N (SequenceAverages.N0 S), (fun y => ψ (g.e.symm y)) = ψ' := ⟨fun x => ψ' (g.e x), funext fun x => congrArg ψ' (Equiv.apply_symm_apply _ _)⟩
  have h1 := h𝒪 X hXX hX _ U (hq A ψ (isMoveField_comap g τ hσ hτ ((preimage_mono hXX).trans hX₀) hX (hg.map j hj X hX) hN hNj hA))
  rw [g.pair_moved] at h1
  exact h1

omit [NeZero N] in
/-- The transport commutes with the restriction. -/
theorem pair_restrict (g : LatSym S) {X Y : Set Torus} (q : RetainedSmallField.PairOn (N := N) S X) :
    restrictPairTo S (g.E '' X) (g.E '' Y) (g.pair q) = g.pair (restrictPairTo S X Y q) := by
  refine Prod.ext (funext (g.bond_cases fun μ x h => ?_)) (funext (g.bond_cases fun μ x h => ?_))
  · refine Eq.trans ?_ (g.pair_fst _ h).symm
    exact g.value_pair q μ x
  · refine Eq.trans ?_ (g.pair_snd _ h).symm
    exact g.value_second q μ x

omit [NeZero N] in
theorem real_restrict (g : LatSym S) {X Y : Set Torus} (U : SupportedConfig S (fineSet S X) N) :
    restrictRealTo S (g.E '' X) (g.E '' Y) (g.real U) = g.real (restrictRealTo S X Y U) := by
  refine funext (g.bond_cases fun μ x h => ?_)
  refine (g.value_real U μ x).trans (Eq.symm ((g.cfg_apply _ μ x).trans ?_))
  exact configValue_on S _ h

/-- **The classes of the recursion are carried**, if the sets `𝒟_m` are. -/
theorem carriedOn_pairClass {hG : G.LieInput} {Q : PairSetting hG S} {g : LatSym S} {n : ℕ} {W : Set Fine} (τ : GridMap S S n W) (hσ : τ.σ = g.σ)
    (hτ : ∀ x, τ.map x = g.e x) {X₀ : Set Torus} (hX₀ : fineSet S X₀ ⊆ W) (hg : KeepsDomains g n) (hN : 7 ≤ SequenceAverages.N0 S)
    (hNn : 4 * (S.L ^ n + 2) < SequenceAverages.N0 S) {h : ℝ} {𝒟 : ℕ → RealPairSets S N} (h𝒟 : ∀ m ≤ n, CarriedOn g X₀ m (𝒟 m)) :
    ∀ m ≤ n, CarriedOn g X₀ m (pairClass Q h 𝒟 m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm X hXX hX q U hq
    obtain ⟨h1, h2⟩ := mem_pairClass.1 hq
    refine mem_pairClass.2 ⟨h𝒟 m hm X hXX hX q U h1, fun j hj hj1 Y' hY' hd => ?_⟩
    obtain ⟨Y, rfl⟩ : ∃ Y, g.E '' Y = Y' := ⟨g.E ⁻¹' Y', image_preimage_eq _ hg.surj⟩
    have hYX : Y ⊆ X := (image_subset_image_iff g.E_inj).1 hY'
    have hjn := hj.le.trans hm
    have hNj : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S :=
      (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.pow_le_pow_right S.Lpos hjn) 2)).trans_lt hNn
    have hY := hg.comap j hjn Y hd
    have h3 := (ih j hj hjn).moveArgs (Q := Q) (h := h) τ hσ hτ hX₀ hg hjn hN hNj Y (hYX.trans hXX) hY _ _ (h2 j hj hj1 Y hYX hY)
    show (restrictPairTo S (g.E '' X) (g.E '' Y) (g.pair q), restrictRealTo S (g.E '' X) (g.E '' Y) (g.real U)) ∈ _
    rw [pair_restrict g, real_restrict g]
    exact h3

/-! ### The condition of a step -/

/-- A domain contains a point of the lattice `T_j`. -/
theorem exists_mem_TL {j : ℕ} {X : Set Torus} (hX : IsLocDomain S j X) {x : Torus} (hx : x ∈ X) : ∃ z ∈ X, z ∈ S.TL j := by
  obtain ⟨C, hC, rfl, -⟩ := hX
  obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 hx
  refine ⟨c, mem_iUnion₂.2 ⟨c, hc, Metric.mem_closedBall_self (half_pos (gridSide_pos S S.mM j)).le⟩, ?_⟩
  refine lat_subset (q := S.L ^ S.mM) ?_ (hC hc)
  unfold gridSide
  push_cast
  ring

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}

/-- **The condition of a step on the arguments of its old terms**, on the torus: it suffices that the sets of the arguments are carried by the symmetries of the
grid `𝗋`, on the domains in a set which fits in half the torus, or without a translation on all domains. -/
theorem argsSymmetric_of_carriedOn (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) (hOD : 𝒢.OD.IsTorus)
    {ρ' : CubeGrid (SequenceAverages.N0 𝒢.S)}
    (hT : ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (τ : GridMap 𝒢.S 𝒢.S n (gfine 𝒢.S (n + 1) W)) {h : LatticeSymm (stepGrid 𝒢.S 𝒢.step.lt_k).num},
      h ∈ (stepGrid 𝒢.S 𝒢.step.lt_k).gridSymms ρ' → τ.σ = h.perm → (∀ x, τ.map x = (gridLatSym 𝒢.step.lt_k h).e x) →
      h.shift = 0 ∨ FitsHalfTorus ((stepGrid 𝒢.S 𝒢.step.lt_k).unionSites W) →
      ∀ j, 1 ≤ j → j ≤ n → CarriedOn (gridLatSym 𝒢.step.lt_k h) (gset 𝒢.S (n + 1) W) j (fun Y => (𝒞.T j).dom.arg Y)) : X.ArgsSymmetric 𝒱 ρ' := by
  intro W m h hh hσ hτ hc Z hZ q U hq q' U' hqq hUU j X' z' hz' hX'
  have hs := (CubeGrid.mem_gridSymms.1 hh).1
  set g := gridLatSym 𝒢.step.lt_k h with hg
  have hτg : ∀ x, m.τ.map x = g.e x := fun x => (hτ x).trans (gridLatSym_e 𝒢.step.lt_k hs x).symm
  have hgd : KeepsDomains g (n + 1) := keepsDomains_gridLatSym 𝒢.step.lt_k h
  obtain ⟨hj1, hjn, hzT, hXd, hzX, -⟩ := hz'
  have him : m.im Z = Z.image h.site := Finset.image_congr fun c hc' => cubeφ_eq_site m.τ 𝒢.step.lt_k le_rfl 𝒢.step.lt_k hτ
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, (refSite_mem_gfine 𝒢.S 𝒢.step.lt_k W c).2 (hZ hc')⟩)
  have e1 : X.gs (m.im Z) = g.E '' X.gs Z := by rw [him]; exact (image_gset 𝒢.step.lt_k hs Z).symm
  obtain ⟨Y, rfl⟩ : ∃ Y, g.E '' Y = X' := ⟨g.E ⁻¹' X', image_preimage_eq _ hgd.surj⟩
  have hYZ : Y ⊆ X.gs Z := (image_subset_image_iff g.E_inj).1 (hX'.trans e1.subset)
  have hY := hgd.comap j (hjn.trans (Nat.le_succ n)) Y hXd
  obtain ⟨y, hy, -⟩ := hzX
  obtain ⟨z, hz, hzL⟩ := exists_mem_TL hY hy
  have h1 := hq j Y z ⟨hj1, hjn, by rw [hOD.Zs j hj1 hjn]; exact hzL, hY, hz, by rw [hOD.Λ j hj1 hjn]; exact subset_univ _⟩ hYZ
  have h2 := hT m.τ hh hσ hτg hc j hj1 hjn Y (hYZ.trans (gset_mono hZ)) hY _ _ h1
  -- the transports are determined by the correspondence
  have hb : ∀ {μ x}, (μ, x) ∈ supportBondSet 𝒢.S (fineSet 𝒢.S Y) → (μ, x) ∈ supportBondSet 𝒢.S (fineSet 𝒢.S (X.gs Z)) := fun hx =>
    ⟨preimage_mono hYZ hx.1, preimage_mono hYZ hx.2⟩
  have hb' : ∀ {μ x}, (μ, x) ∈ supportBondSet 𝒢.S (fineSet 𝒢.S Y) → (m.τ.σ μ, m.τ.map x) ∈ supportBondSet 𝒢.S (fineSet 𝒢.S (X.gs (m.im Z))) := fun {μ x} hx => by
    rw [e1, hσ, hτg]; exact g.mem_bond.2 (hb hx)
  have eσ : ∀ μ, m.τ.σ μ = g.σ μ := fun μ => congrArg (· μ) hσ
  have e2 : restrictPairTo 𝒢.S (X.gs (m.im Z)) (g.E '' Y) q' = g.pair (restrictPairTo 𝒢.S (X.gs Z) Y q) := by
    refine Prod.ext (funext (g.bond_cases fun μ x hx => ?_)) (funext (g.bond_cases fun μ x hx => ?_))
    · refine Eq.trans ?_ (g.pair_fst _ hx).symm
      show pairConfig 𝒢.S q' (g.σ μ) (g.e x) = pairConfig 𝒢.S q μ x
      rw [← eσ, ← hτg]
      exact (configValue_on 𝒢.S _ (hb' hx)).trans ((hqq μ x (hb hx) (hb' hx)).1.trans (configValue_on 𝒢.S _ (hb hx)).symm)
    · refine Eq.trans ?_ (g.pair_snd _ hx).symm
      show formValue 𝒢.S _ q'.2 (g.σ μ) (g.e x) = formValue 𝒢.S _ q.2 μ x
      rw [← eσ, ← hτg]
      exact (formValue_on 𝒢.S _ (hb' hx)).trans ((hqq μ x (hb hx) (hb' hx)).2.trans (formValue_on 𝒢.S _ (hb hx)).symm)
  have e3 : restrictRealTo 𝒢.S (X.gs (m.im Z)) (g.E '' Y) U' = g.real (restrictRealTo 𝒢.S (X.gs Z) Y U) := by
    refine funext (g.bond_cases fun μ x hx => ?_)
    refine Eq.trans ?_ ((g.cfg_apply _ μ x).trans (configValue_on 𝒢.S _ hx)).symm
    show supportedConfigValue 𝒢.S _ U' (g.σ μ) (g.e x) = supportedConfigValue 𝒢.S _ U μ x
    rw [← eσ, ← hτg]
    exact (configValue_on 𝒢.S _ (hb' hx)).trans ((hUU μ x (hb hx) (hb' hx)).trans (configValue_on 𝒢.S _ (hb hx)).symm)
  rw [e2, e3]
  exact h2

end CoreLean.WilsonLoop

end
