module

public import CoreLean.WilsonLoop.Core.VanishingTerms
public import CoreLean.WilsonLoop.Core.GridSymmetry
public import CoreLean.WilsonLoop.Core.RegularTermsLink

@[expose] public section

/-!
# A family of `𝐑`-terms from functions which are defined where a construction reads its terms

Core, `def:other-terms`(i) and `thm:step-density`(iii): the domain of a term which a step creates consists of the pairs over which every pair which
the step forms lies in the domain of the term which is read there. Let `Dat X` be a set of pairs on `X^{∼w}` at which the construction is possible,
and `val X` its value. The domain of the term is the set of the pairs whose transforms by the gauge transformations with values in `G`, and by the
isometries of `def:other-terms`(i) which preserve the grids, all lie in the sets `Dat`; so the invariance of the domains holds by definition, and the
clauses of `RTermFamily.IsBounded` follow from the equality of the values.

* `CubeGrid.gridSymms`: the group of the translations and coordinate permutations which preserve the grid `𝗋_j`.
* `PairOn.transport_transport`: the composition of transports.
* `IsReadTerm`: the properties of `Dat` and `val`.
* `RTermFamily.ofRead`, `IsReadTerm.isBounded`: the family and its class.
-/

open Finset

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} [NeZero n]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The isometries which preserve the grids -/

/-- **The translations and coordinate permutations of the torus which preserve the grid `ρ = 𝗋_j`** (Core, `def:other-terms`(i)), as symmetries of the
lattice of the cubes of `π = π_j`. -/
def CubeGrid.gridSymms (π ρ : CubeGrid n) : Subgroup (LatticeSymm π.num) where
  carrier := {h | (∀ μ, h.sign μ = true) ∧ ∃ h' : LatticeSymm ρ.num, ρ.liftSymm h' = π.liftSymm h}
  one_mem' := ⟨fun _ ↦ rfl, 1, by rw [ρ.liftSymm_one, π.liftSymm_one]⟩
  mul_mem' := by
    rintro h k ⟨hs, h', eh⟩ ⟨ks, k', ek⟩
    exact ⟨fun μ ↦ by rw [LatticeSymm.sign_mul, hs, ks]; rfl, h' * k', by rw [ρ.liftSymm_mul, π.liftSymm_mul, eh, ek]⟩
  inv_mem' := by
    rintro h ⟨hs, h', eh⟩
    exact ⟨fun μ ↦ by rw [LatticeSymm.sign_inv, hs], h'⁻¹, by rw [ρ.liftSymm_inv, π.liftSymm_inv, eh]⟩

theorem CubeGrid.mem_gridSymms {π ρ : CubeGrid n} {h : LatticeSymm π.num} :
    h ∈ π.gridSymms ρ ↔ (∀ μ, h.sign μ = true) ∧ π.centre h.shift ∈ Set.range ρ.centre := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨h', e⟩ ↦ ⟨h'.shift, congrArg LatticeSymm.shift e⟩, fun ⟨c, e⟩ ↦ ⟨⟨h.perm, h.sign, c⟩, ?_⟩⟩
  show (⟨h.perm, h.sign, ρ.centre c⟩ : LatticeSymm n) = ⟨h.perm, h.sign, π.centre h.shift⟩
  rw [e]

namespace PairOn

variable {G : GaugeGroup N} {X Y Z : Finset (Site n)}

/-- **The transports compose**, along symmetries which do not reverse directions. -/
theorem transport_transport {h k l : LatticeSymm n} (e : l = h * k) (hs : ∀ μ, h.sign μ = true) (ks : ∀ μ, k.sign μ = true)
    (hY : Y = X.image k.site) (hZ : Z = Y.image h.site) (hZ' : Z = X.image l.site) (q : PairOn N X) :
    (q.transport k hY).transport h hZ = q.transport l hZ' := by
  subst e
  have hb : ∀ b : bondsIn Z, preBondIn k hY (preBondIn h hZ b) = preBondIn (h * k) hZ' b := fun b ↦ Subtype.ext (h.preBond_mul k b.1).symm
  have hl : ∀ μ, (h * k).sign μ = true := fun μ ↦ by rw [LatticeSymm.sign_mul, hs, ks]; rfl
  ext b : 2
  · rw [transport_U, transport_U, transport_U, ite_eq_left (hs _), ite_eq_left (ks _), ite_eq_left (hl _), hb]
  · rw [transport_J, transport_J, transport_J, ite_eq_left (hs _), ite_eq_left (ks _), ite_eq_left (hl _), hb]

/-- The transport along the identity. -/
theorem transport_eq_self {l : LatticeSymm n} (e : l = 1) (hX : X = X.image l.site) (q : PairOn N X) : q.transport l hX = q := by
  subst e
  have hb : ∀ b : bondsIn X, preBondIn 1 hX b = b := fun b ↦ Subtype.ext (LatticeSymm.preBond_one b.1)
  have hs : ∀ μ, (1 : LatticeSymm n).sign μ = true := fun _ ↦ rfl
  ext b : 2
  · rw [transport_U, ite_eq_left (hs _), hb]
  · rw [transport_J, ite_eq_left (hs _), hb]

variable (G) in
/-- **A real pair up to the second entry at the bonds which are not interior.** -/
def IsRealInner (q : PairOn N X) : Prop := ∃ q₀ : PairOn N X, q₀.IsReal G ∧ q.EqInner q₀

theorem IsReal.isRealInner {q : PairOn N X} (hq : q.IsReal G) : q.IsRealInner G := ⟨q, hq, rfl, fun _ _ ↦ rfl⟩

theorem IsRealInner.congr {q q' : PairOn N X} (hq : q.IsRealInner G) (h : q.EqInner q') : q'.IsRealInner G := by
  obtain ⟨q₀, h0, h1⟩ := hq
  exact ⟨q₀, h0, h.symm.trans h1⟩

theorem IsRealInner.gauge {q : PairOn N X} (hq : q.IsRealInner G) {u : Site n → GLN} (hu : ∀ x, u x ∈ G.carrier) : (q.gauge u).IsRealInner G := by
  obtain ⟨q₀, h0, h1⟩ := hq
  exact ⟨_, h0.gauge hu, h1.gauge u⟩

theorem IsRealInner.transport {q : PairOn N X} (hq : q.IsRealInner G) {h : LatticeSymm n} (hs : ∀ μ, h.sign μ = true) {hY : Y = X.image h.site} :
    (q.transport h hY).IsRealInner G := by
  obtain ⟨q₀, h0, h1⟩ := hq
  exact ⟨_, h0.transport, h1.transport hs⟩

end PairOn

omit [NeZero n] in
/-- The image of a set which fits in half the torus, under an isometry which does not reverse directions, fits in half the torus. -/
theorem FitsHalfTorus.image_site {X : Finset (Site n)} (hX : FitsHalfTorus X) {h : LatticeSymm n} (hs : ∀ μ, h.sign μ = true) :
    FitsHalfTorus (X.image h.site) := by
  obtain ⟨x, d, hd, hx⟩ := hX
  refine ⟨h.site x, d, hd, fun y hy μ ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
  have e : (h.site z - h.site x) μ = (z - x) (h.perm.symm μ) := by
    show h.eps (h.perm.symm μ) * z (h.perm.symm μ) + h.shift μ - (h.eps (h.perm.symm μ) * x (h.perm.symm μ) + h.shift μ) = z (h.perm.symm μ) - x (h.perm.symm μ)
    rw [show h.eps (h.perm.symm μ) = 1 from ite_eq_left (hs _), one_mul, one_mul, add_sub_add_right_eq_sub]
  rw [e]
  exact hx z hz _

/-! ### The invariant core -/

variable {π ρ : CubeGrid n}

/-- The set `X^{∼w}`. -/
abbrev termSites (π : CubeGrid n) (w : ℕ) (X : Finset π.Idx) : Finset (Site n) := π.unionSites (Cubes.enlargeIter w X)

theorem termSites_image (w : ℕ) (h : LatticeSymm π.num) (X : Finset π.Idx) :
    termSites π w (X.image h.site) = (termSites π w X).image (π.liftSymm h).site := by
  rw [termSites, Cubes.enlargeIter_image_site, π.unionSites_image_site]

/-- **The isometries under which the terms are covariant at a pair** (Core, `def:other-terms`(i)): the coordinate permutations at a real pair, and, if the set
fits in half the torus, the translations at every pair and the compositions of both at a real pair. -/
def IsCarried (G : GaugeGroup N) {X : Finset (Site n)} (h : LatticeSymm π.num) (q : PairOn N X) : Prop :=
  h.perm = 1 ∧ FitsHalfTorus X ∨ q.IsRealInner G ∧ (FitsHalfTorus X ∨ h.shift = 0)

/-- **The properties of a function which is formed at the pairs of the sets `Dat X`** (Core, `thm:step-density`(iii)). -/
structure IsReadTerm (G : GaugeGroup N) (w : ℕ) (Dat : (X : Finset π.Idx) → Set (PairOn N (termSites π w X)))
    (val : (X : Finset π.Idx) → PairOn N (termSites π w X) → ℂ) (𝔘 : (X : Finset π.Idx) → Set (PairOn N (termSites π w X))) (ρ : CubeGrid n)
    (ϱ κ : ℝ) : Prop where
  width_eq : w = 0 ∨ w = 3
  subset : ∀ X ∈ Cubes.domains π.num, ∀ q ∈ Dat X, (∀ b, q.J b ∈ G.lieC) → q ∈ 𝔘 X
  /-- The construction reads the second entry at the interior bonds only. -/
  interior : ∀ X, ∀ q ∈ Dat X, ∀ q', q.EqInner q' → q' ∈ Dat X ∧ val X q' = val X q
  norm_le : ∀ X ∈ Cubes.domains π.num, ∀ q ∈ Dat X, ‖val X q‖ ≤ ϱ * Real.exp (-κ * π.linSize X)
  holo : ∀ X ∈ Cubes.domains π.num, PairOn.HolomorphicAlong G Set.univ (Dat X) (val X)
  gauge : ∀ X ∈ Cubes.domains π.num, ∀ q ∈ Dat X, q.IsReal G → ∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → q.gauge u ∈ Dat X →
    val X (q.gauge u) = val X q
  transport : ∀ X ∈ Cubes.domains π.num, ∀ h ∈ π.gridSymms ρ, ∀ q ∈ Dat X, (h.perm = 1 ∧ FitsHalfTorus (termSites π w X) ∨ h.shift = 0 ∧ q.IsReal G) →
    q.transport (π.liftSymm h) (termSites_image w h X) ∈ Dat (X.image h.site) →
      val (X.image h.site) (q.transport (π.liftSymm h) (termSites_image w h X)) = val X q
  /-- The construction is possible over the pairs which are gauge equivalent to the trivial pair. -/
  trivial : ∀ X, Cubes.IsConn X → ∀ h ∈ π.gridSymms ρ, PairOn.trivialOrbit G ⊆ Dat (X.image h.site)

namespace RTermFamily

variable (G : GaugeGroup N) (w : ℕ) (Dat : (X : Finset π.Idx) → Set (PairOn N (termSites π w X)))
  (val : (X : Finset π.Idx) → PairOn N (termSites π w X) → ℂ) (ρ)

/-- The largest invariant subset of the sets `Dat X`. -/
def coreDomain (X : Finset π.Idx) : Set (PairOn N (termSites π w X)) :=
  {q | (∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → q.gauge u ∈ Dat X) ∧
    ∀ h ∈ π.gridSymms ρ, IsCarried G h q → ∀ (Y : Finset π.Idx) (_ : Y = X.image h.site) (e : termSites π w Y = (termSites π w X).image (π.liftSymm h).site)
      (u : Site n → GLN), (∀ x, u x ∈ G.carrier) → (q.gauge u).transport (π.liftSymm h) e ∈ Dat Y}

open Classical in
/-- **The family of `𝐑`-terms of a function formed at the pairs of the sets `Dat X`**, with the value `0` off the domain. -/
def ofRead : RTermFamily N π := ⟨w, coreDomain ρ G w Dat, fun X q ↦ if q ∈ coreDomain ρ G w Dat X then val X q else 0⟩

variable {G w Dat val ρ}

theorem coreDomain_subset (X : Finset π.Idx) : coreDomain ρ G w Dat X ⊆ Dat X := fun q hq ↦ by
  have h := hq.1 1 fun _ ↦ G.carrier.one_mem
  rwa [PairOn.gauge_one] at h

/-- The value of the family at a pair of its domain. -/
theorem ofRead_apply {X : Finset π.Idx} {q : PairOn N (termSites π w X)} (hq : q ∈ coreDomain ρ G w Dat X) : (ofRead ρ G w Dat val).toFun X q = val X q :=
  ite_eq_left hq

theorem gauge_mem_coreDomain {X : Finset π.Idx} {q : PairOn N (termSites π w X)} (hq : q ∈ coreDomain ρ G w Dat X) {v : Site n → GLN}
    (hv : ∀ x, v x ∈ G.carrier) : q.gauge v ∈ coreDomain ρ G w Dat X := by
  refine ⟨fun u hu ↦ ?_, fun h hh hc Y hY e u hu ↦ ?_⟩
  · rw [PairOn.gauge_gauge]
    exact hq.1 _ fun x ↦ G.carrier.mul_mem (hu x) (hv x)
  · rw [PairOn.gauge_gauge]
    refine hq.2 h hh (hc.imp_right (And.imp_left fun hr ↦ ?_)) Y hY e _ fun x ↦ G.carrier.mul_mem (hu x) (hv x)
    have h1 := hr.gauge (u := v⁻¹) fun x ↦ G.carrier.inv_mem (hv x)
    rwa [PairOn.gauge_gauge, inv_mul_cancel, PairOn.gauge_one] at h1

/-- **The core is carried by the isometries.** -/
theorem transport_mem_coreDomain {X Y : Finset π.Idx} {k : LatticeSymm π.num} (hk : k ∈ π.gridSymms ρ) (hY : Y = X.image k.site)
    (e : termSites π w Y = (termSites π w X).image (π.liftSymm k).site) {q : PairOn N (termSites π w X)} (hq : q ∈ coreDomain ρ G w Dat X)
    (hc : IsCarried G k q) : q.transport (π.liftSymm k) e ∈ coreDomain ρ G w Dat Y := by
  have key : ∀ u : Site n → GLN, (q.transport (π.liftSymm k) e).gauge u = (q.gauge (u ∘ (π.liftSymm k).site)).transport (π.liftSymm k) e := fun u ↦ by
    rw [PairOn.transport_gauge]
    congr 1
    funext y
    simp [LatticeSymm.site_invSite]
  refine ⟨fun u hu ↦ ?_, fun h hh hc' Z hZ e' u hu ↦ ?_⟩
  · rw [key]
    exact hq.2 k hk hc Y hY e _ fun x ↦ hu _
  · have e₁ : π.liftSymm (h * k) = π.liftSymm h * π.liftSymm k := π.liftSymm_mul h k
    have hZ' : Z = X.image (h * k).site := by
      rw [hZ, hY, image_image]
      exact image_congr fun x _ ↦ (h.mul_site k x).symm
    have e₂ : termSites π w Z = (termSites π w X).image (π.liftSymm (h * k)).site := by rw [hZ']; exact termSites_image w _ X
    rw [key, PairOn.transport_transport e₁ hh.1 hk.1 e e' e₂]
    refine hq.2 (h * k) (mul_mem hh hk) ?_ Z hZ' e₂ _ fun x ↦ hu _
    have hX : termSites π w X = (termSites π w Y).image (π.liftSymm k⁻¹).site := by
      rw [← termSites_image, hY, image_image]
      have h3 : (k⁻¹).site ∘ k.site = id := by
        funext x
        rw [LatticeSymm.site_inv]
        exact k.invSite_site x
      rw [h3, image_id]
    have hfit : FitsHalfTorus (termSites π w Y) → FitsHalfTorus (termSites π w X) := fun hf ↦ by
      rw [hX]
      exact hf.image_site (inv_mem hk).1
    have hback : (q.transport (π.liftSymm k) e).IsRealInner G → q.IsRealInner G := fun hr ↦ by
      have hki : π.liftSymm k⁻¹ * π.liftSymm k = 1 := by rw [π.liftSymm_inv, inv_mul_cancel]
      have h1 := hr.transport (h := π.liftSymm k⁻¹) (hY := hX) (inv_mem hk).1
      have hX1 : termSites π w X = (termSites π w X).image (π.liftSymm k⁻¹ * π.liftSymm k).site := by
        rw [hki, show (1 : LatticeSymm n).site = id from funext LatticeSymm.one_site, image_id]
      have hs : ∀ μ, (π.liftSymm k).sign μ = true := hk.1
      have hs' : ∀ μ, (π.liftSymm k⁻¹).sign μ = true := (inv_mem hk).1
      rwa [PairOn.transport_transport rfl hs' hs e hX hX1, PairOn.transport_eq_self hki hX1] at h1
    rcases hc with ⟨hp, hf⟩ | ⟨hr, hf | hk0⟩
    · rcases hc' with ⟨hp', -⟩ | ⟨hr', -⟩
      · exact .inl ⟨by rw [LatticeSymm.perm_mul, hp, hp', one_mul], hf⟩
      · exact .inr ⟨hback hr', .inl hf⟩
    · exact .inr ⟨hr, .inl hf⟩
    · rcases hc' with ⟨-, hf⟩ | ⟨-, hf | hh0⟩
      · exact .inr ⟨hr, .inl (hfit hf)⟩
      · exact .inr ⟨hr, .inl (hfit hf)⟩
      · exact .inr ⟨hr, .inr (by rw [LatticeSymm.shift_mul, hk0, LatticeSymm.site_zero, hh0])⟩

end RTermFamily

open RTermFamily in
/-- **The family of a function which is formed at the pairs of the sets `Dat X` is a family of `𝐑`-terms** (Core, `def:other-terms`(i)). -/
theorem IsReadTerm.isBounded {G : GaugeGroup N} {w : ℕ} {Dat : (X : Finset π.Idx) → Set (PairOn N (termSites π w X))}
    {val : (X : Finset π.Idx) → PairOn N (termSites π w X) → ℂ} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (termSites π w X))} {ϱ κ : ℝ}
    (H : IsReadTerm G w Dat val 𝔘 ρ ϱ κ) : (ofRead ρ G w Dat val).IsBounded G 𝔘 ρ ϱ κ := by
  -- the values at a real pair up to the bonds which are not interior, for the translations and the permutations
  have hgen : ∀ X ∈ Cubes.domains π.num, ∀ h ∈ π.gridSymms ρ, ∀ (Y : Finset π.Idx) (_ : Y = X.image h.site)
      (e : termSites π w Y = (termSites π w X).image (π.liftSymm h).site), ∀ q ∈ coreDomain ρ G w Dat X,
        (h.perm = 1 ∧ FitsHalfTorus (termSites π w X) ∨ h.shift = 0 ∧ q.IsRealInner G) → val Y (q.transport (π.liftSymm h) e) = val X q := by
    rintro X hX h hh _ rfl e q hq hc
    have h1 := coreDomain_subset _ (transport_mem_coreDomain hh rfl e hq (hc.imp_right fun h0 ↦ ⟨h0.2, .inr h0.1⟩))
    rcases hc with hc | ⟨h0, q₀, hr, he⟩
    · exact H.transport X hX h hh q (coreDomain_subset _ hq) (.inl hc) h1
    · obtain ⟨a1, a2⟩ := H.interior X q (coreDomain_subset _ hq) q₀ he
      obtain ⟨b1, b2⟩ := H.interior _ _ h1 _ (he.transport (hY := e) hh.1)
      rw [← a2, ← b2]
      exact H.transport X hX h hh q₀ a1 (.inr ⟨h0, hr⟩) b1
  -- the compositions of both
  have hval : ∀ X ∈ Cubes.domains π.num, ∀ h ∈ π.gridSymms ρ, ∀ (Y : Finset π.Idx) (_ : Y = X.image h.site)
      (e : termSites π w Y = (termSites π w X).image (π.liftSymm h).site), ∀ q ∈ coreDomain ρ G w Dat X, IsCarried G h q →
        val Y (q.transport (π.liftSymm h) e) = val X q := by
    intro X hX h hh Y hY e q hq hc
    rcases hc with hc | ⟨hr, hf | h0⟩
    · exact hgen X hX h hh Y hY e q hq (.inl hc)
    · obtain ⟨p, hp⟩ : ∃ p : LatticeSymm π.num, p = ⟨h.perm, h.sign, 0⟩ := ⟨_, rfl⟩
      have hp0 : p.shift = 0 := by rw [hp]
      have hps : ∀ μ, p.sign μ = true := fun μ ↦ by rw [hp]; exact hh.1 μ
      have hpm : p ∈ π.gridSymms ρ := CubeGrid.mem_gridSymms.2 ⟨hps, by
        rw [hp0]
        exact ⟨0, (funext fun _ ↦ blockCtr_zero : ρ.centre 0 = 0).trans (funext fun _ ↦ blockCtr_zero : π.centre 0 = 0).symm⟩⟩
      have htm : LatticeSymm.translation h.shift ∈ π.gridSymms ρ := CubeGrid.mem_gridSymms.2 ⟨fun _ ↦ rfl, (CubeGrid.mem_gridSymms.1 hh).2⟩
      have eh : h = LatticeSymm.translation h.shift * p := by
        refine LatticeSymm.ext ?_ (funext fun μ ↦ ?_) ?_
        · rw [hp]; rfl
        · rw [LatticeSymm.sign_mul, hps, hh.1]; rfl
        · rw [LatticeSymm.shift_mul, hp0, LatticeSymm.site_zero]; rfl
      have hW : X.image p.site ∈ Cubes.domains π.num := Cubes.mem_domains.2 ((p.cubeMap.isConn_image (subset_univ X)).2 (Cubes.mem_domains.1 hX))
      have eW := termSites_image (π := π) w p X
      have hq₁ := transport_mem_coreDomain hpm rfl eW hq (.inr ⟨hr, .inr hp0⟩)
      have hY' : Y = (X.image p.site).image (LatticeSymm.translation h.shift).site := by
        rw [hY, image_image]
        refine image_congr fun x _ ↦ ?_
        conv_lhs => rw [eh]
        exact LatticeSymm.mul_site _ _ x
      have e' : termSites π w Y = (termSites π w (X.image p.site)).image (π.liftSymm (LatticeSymm.translation h.shift)).site := by
        conv_lhs => rw [hY']
        exact termSites_image w _ _
      have hf' : FitsHalfTorus (termSites π w (X.image p.site)) := by
        rw [eW]
        exact hf.image_site hps
      have eq := PairOn.transport_transport (h := π.liftSymm (LatticeSymm.translation h.shift)) (k := π.liftSymm p) (l := π.liftSymm h)
        ((congrArg π.liftSymm eh).trans (π.liftSymm_mul _ _)) (fun _ ↦ rfl) hps eW e' e q
      rw [← eq, hgen _ hW _ htm Y hY' e' _ hq₁ (.inl ⟨rfl, hf'⟩)]
      exact hgen X hX p hpm _ rfl eW q hq (.inr ⟨hp0, hr⟩)
    · exact hgen X hX h hh Y hY e q hq (.inr ⟨h0, hr⟩)
  -- one side is defined if the other is
  have hback : ∀ X, ∀ h ∈ π.gridSymms ρ, ∀ (Y : Finset π.Idx) (_ : Y = X.image h.site)
      (e : termSites π w Y = (termSites π w X).image (π.liftSymm h).site), ∀ q : PairOn N (termSites π w X), IsCarried G h q →
        q.transport (π.liftSymm h) e ∈ coreDomain ρ G w Dat Y → q ∈ coreDomain ρ G w Dat X := by
    intro X h hh Y hY e q hc hq
    have hki : π.liftSymm h⁻¹ * π.liftSymm h = 1 := by rw [π.liftSymm_inv, inv_mul_cancel]
    have h3 : (h⁻¹).site ∘ h.site = id := by
      funext x
      rw [LatticeSymm.site_inv]
      exact h.invSite_site x
    have hXY : X = Y.image (h⁻¹).site := by rw [hY, image_image, h3, image_id]
    have hX : termSites π w X = (termSites π w Y).image (π.liftSymm h⁻¹).site := by
      conv_lhs => rw [hXY]
      exact termSites_image w _ Y
    have hX1 : termSites π w X = (termSites π w X).image (π.liftSymm h⁻¹ * π.liftSymm h).site := by
      rw [hki, show (1 : LatticeSymm n).site = id from funext LatticeSymm.one_site, image_id]
    have h1 := transport_mem_coreDomain (inv_mem hh) hXY hX hq (by
      have hfit : FitsHalfTorus (termSites π w X) → FitsHalfTorus (termSites π w Y) := fun hf ↦ by
        rw [e]
        exact hf.image_site hh.1
      rcases hc with ⟨hp, hf⟩ | ⟨hr, hf⟩
      · exact .inl ⟨by rw [LatticeSymm.perm_inv, hp, inv_one], hfit hf⟩
      · refine .inr ⟨hr.transport hh.1, hf.imp hfit fun h0 ↦ ?_⟩
        rw [LatticeSymm.shift_inv]
        funext μ
        show h.eps μ * (0 - h.shift (h.perm μ)) = 0
        rw [h0, Pi.zero_apply, sub_zero, mul_zero])
    have hs : ∀ μ, (π.liftSymm h).sign μ = true := hh.1
    have hs' : ∀ μ, (π.liftSymm h⁻¹).sign μ = true := (inv_mem hh).1
    rwa [PairOn.transport_transport rfl hs' hs e hX hX1, PairOn.transport_eq_self hki hX1] at h1
  have hiso : ∀ X ∈ Cubes.domains π.num, ∀ h ∈ π.gridSymms ρ, ∀ (Y : Finset π.Idx) (_ : Y = X.image h.site)
      (e : termSites π w Y = (termSites π w X).image (π.liftSymm h).site), ∀ q : PairOn N (termSites π w X), IsCarried G h q →
        (q ∈ coreDomain ρ G w Dat X ∨ q.transport (π.liftSymm h) e ∈ coreDomain ρ G w Dat Y) →
          q ∈ coreDomain ρ G w Dat X ∧ q.transport (π.liftSymm h) e ∈ coreDomain ρ G w Dat Y ∧
            (ofRead ρ G w Dat val).toFun Y (q.transport (π.liftSymm h) e) = (ofRead ρ G w Dat val).toFun X q := by
    intro X hX h hh Y hY e q hc hq
    have h1 : q ∈ coreDomain ρ G w Dat X := hq.elim id (hback X h hh Y hY e q hc)
    have h2 := transport_mem_coreDomain hh hY e h1 hc
    exact ⟨h1, h2, (ofRead_apply h2).trans ((hval X hX h hh Y hY e q h1 hc).trans (ofRead_apply h1).symm)⟩
  have hint : ∀ X, ∀ q ∈ coreDomain ρ G w Dat X, ∀ q', q.EqInner q' → q' ∈ coreDomain ρ G w Dat X := fun X q hq q' he ↦
    ⟨fun u hu ↦ (H.interior _ _ (hq.1 u hu) _ (he.gauge u)).1, fun h hh hc Y hY e u hu ↦
      (H.interior _ _ (hq.2 h hh (hc.imp_right fun hr ↦ ⟨hr.1.congr he.symm, hr.2⟩) Y hY e u hu) _ ((he.gauge u).transport (h := π.liftSymm h) (hY := e) hh.1)).1⟩
  exact
    { width_eq := H.width_eq
      domain_subset := fun X hX q hq ↦ H.subset X hX q (coreDomain_subset X hq)
      gauge_mem := fun X _ q hq v hv ↦ gauge_mem_coreDomain hq hv
      trivial_mem := fun X hX ↦ by
        have hc := Cubes.mem_domains.1 hX
        refine ⟨fun u hu ↦ ?_, fun h hh _ Y hY e u hu ↦ ?_⟩
        · have h1 := H.trivial X hc 1 (one_mem _)
          rw [show (1 : LatticeSymm π.num).site = id from funext LatticeSymm.one_site, image_id] at h1
          exact h1 ⟨u, hu, rfl⟩
        · subst hY
          exact H.trivial X hc h hh ((PairOn.transport_mem_trivialOrbit_iff e).2 ⟨u, hu, rfl⟩)
      holomorphicAlong := fun X hX φ hφ hφ' hm ↦
        ((H.holo X hX).mono (coreDomain_subset X) φ hφ hφ' hm).congr fun z hz ↦ ofRead_apply (hm hz).1
      gauge_invariant := fun X hX q hq hr u hu ↦ (ofRead_apply (gauge_mem_coreDomain hq hu)).trans
        ((H.gauge X hX q (coreDomain_subset X hq) hr u hu (hq.1 u hu)).trans (ofRead_apply hq).symm)
      interior_local := fun X hX q q' he ↦ ⟨⟨fun hq ↦ hint X q hq q' he, fun hq ↦ hint X q' hq q he.symm⟩, by
        by_cases hq : q ∈ coreDomain ρ G w Dat X
        · exact (ofRead_apply hq).trans ((H.interior X q (coreDomain_subset X hq) q' he).2.symm.trans (ofRead_apply (hint X q hq q' he)).symm)
        · exact (ite_eq_right hq).trans (ite_eq_right fun h ↦ hq (hint X q' h q he.symm)).symm⟩
      norm_le := fun X hX q hq ↦ (congrArg norm (ofRead_apply hq)).trans_le (H.norm_le X hX q (coreDomain_subset X hq))
      translationCovariant := fun X hX hf t ht q hq ↦ by
        have hh : LatticeSymm.translation t ∈ π.gridSymms ρ := CubeGrid.mem_gridSymms.2 ⟨fun _ ↦ rfl, ht⟩
        have hY : t +ᵥ X = X.image (LatticeSymm.translation t).site := (LatticeSymm.image_translation_site t X).symm
        have e' : termSites π w (t +ᵥ X) = (termSites π w X).image (π.liftSymm (LatticeSymm.translation t)).site := by
          rw [hY]; exact termSites_image w _ X
        have hv : termSites π w (t +ᵥ X) = π.centre t +ᵥ termSites π w X := (ofRead ρ G w Dat val).sites_vadd t X
        have e : PairOn.transport (Y := termSites π w (t +ᵥ X)) (π.liftSymm (LatticeSymm.translation t)) e' q = PairOn.translate (π.centre t) hv q :=
          PairOn.transport_translation (π.centre t) hv q
        obtain ⟨a, b, c⟩ := hiso X hX _ hh _ hY e' q (.inl ⟨rfl, hf⟩) (hq.imp_right fun h ↦ by rw [e]; exact h)
        rw [e] at b
        exact ⟨a, b, (congrArg ((ofRead ρ G w Dat val).toFun (t +ᵥ X)) e).symm.trans c⟩
      isometryCovariant := fun X hX h hs hc hf q hr hq ↦
        hiso X hX h (CubeGrid.mem_gridSymms.2 ⟨hs, hc⟩) _ rfl _ q (.inr ⟨hr.isRealInner, hf⟩) hq }

end WilsonLoop

end CoreLean

end
