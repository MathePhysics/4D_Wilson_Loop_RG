module

public import CoreLean.WilsonLoop.Core.TorusCollectedSum
public import CoreLean.WilsonLoop.Core.InvariantCore
public import CoreLean.WilsonLoop.Core.TorusFamilies

@[expose] public section

/-!
# The Invariant Domains on Two Tori

The domain of a new `𝐑`-term is the largest subset of a set `Dat X` of pairs which is invariant under the gauge transformations and the isometries of the grid (`InvariantCore`). If the sets `Dat`
of two tori correspond along the small shifts, so do the domains: an isometry of the second torus is a permutation of the coordinates, which is an isometry of the first torus, and a translation,
which is added to the vector of the shift.

## Main Statements

* `LocalShift.map_add_unit`, `LocalShift.permShift`: a shift preserves the bonds; the shift of the permuted set.
* `coreDomain_shift`: **the invariant domains correspond along a shift**.
* `RTermFamily.realPart_agrees`: the families of the real parts agree if the domains and the values are carried in both directions.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Cubes CubeGrid Blocks

variable {N : ℕ} {n n' : ℕ} [NeZero n] [NeZero n']

namespace LocalShift

variable {d : ℕ} {Y : Set (Site n)} (τ : LocalShift n n' d Y)

omit [NeZero n] [NeZero n'] in
/-- **A shift preserves the bonds** of its set. -/
theorem map_add_unit {x : Site n} {μ : Fin 4} (hx : x ∈ Y) (hxe : x + unit n μ ∈ Y) : τ.map (x + unit n μ) = τ.map x + unit n' μ := by
  have hu : ∀ (m : ℕ) ν, (unit m μ) ν = (((if ν = μ then 1 else 0 : ℤ)) : ZMod m) := fun m ν => by
    by_cases h : ν = μ
    · subst h; simp [unit]
    · simp [unit, h]
  funext ν
  have h1 : ((τ.lift (x + unit n μ) ν : ℤ) : ZMod n) = ((τ.lift x ν + (if ν = μ then 1 else 0) : ℤ) : ZMod n) := by
    rw [τ.lift_spec _ hxe, Int.cast_add, τ.lift_spec _ hx, ← hu]; rfl
  have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have h3 := τ.lift_box _ hx ν
  have h4 := τ.lift_box _ hxe ν
  have h5 := τ.side_lt.1
  have h6 : τ.lift x ν + (if ν = μ then 1 else 0) - τ.lift (x + unit n μ) ν = 0 := Int.eq_zero_of_abs_lt_dvd h2 (by split_ifs <;> exact abs_lt.2 ⟨by omega, by omega⟩)
  show ((τ.lift (x + unit n μ) ν + τ.v ν : ℤ) : ZMod n') = ((τ.lift x ν + τ.v ν : ℤ) : ZMod n') + unit n' μ ν
  rw [hu, ← Int.cast_add]
  exact congrArg _ (by omega)

include τ in
omit [NeZero n] in
/-- The set of a shift fits in half the torus. -/
theorem fitsHalfTorus (hn : 3 ≤ n) {A : Finset (Site n)} (hA : (A : Set (Site n)) ⊆ Y) : FitsHalfTorus A := by
  have : NeZero n := ⟨by omega⟩
  have h5 := τ.side_lt.1
  refine ⟨fun μ => (τ.corner μ : ZMod n), τ.side - 1, by omega, fun y hy μ => ?_⟩
  have h1 := τ.lift_box y (hA hy) μ
  have h2 : (y - fun μ => (τ.corner μ : ZMod n)) μ = (((τ.lift y μ - τ.corner μ).toNat : ℕ) : ZMod n) := by
    show y μ - (τ.corner μ : ZMod n) = _
    rw [← τ.lift_spec y (hA hy) μ, ← Int.cast_sub, ← Int.cast_natCast (R := ZMod n), Int.toNat_of_nonneg (by omega)]
  rw [h2, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- **The shift of the permuted set**, followed by a translation of the second torus. -/
def permShift (p : Equiv.Perm (Fin 4)) (u : Fin 4 → ℤ) (hu : ∀ μ, (d : ℤ) ∣ u μ) (Z : Set (Site n)) (hZ : ∀ z ∈ Z, (fun μ => z (p μ)) ∈ Y) : LocalShift n n' d Z where
  lift z ν := τ.lift (fun μ => z (p μ)) (p.symm ν)
  v ν := τ.v (p.symm ν) + u ν
  corner ν := τ.corner (p.symm ν)
  side := τ.side
  lift_spec z hz ν := by rw [τ.lift_spec _ (hZ z hz), Equiv.apply_symm_apply]
  lift_box z hz ν := τ.lift_box _ (hZ z hz) _
  side_lt := τ.side_lt
  dvd ν := dvd_add (τ.dvd _) (hu ν)

omit [NeZero n] [NeZero n'] in
theorem permShift_map (p : Equiv.Perm (Fin 4)) (u : Fin 4 → ℤ) (hu : ∀ μ, (d : ℤ) ∣ u μ) (Z : Set (Site n)) (hZ : ∀ z ∈ Z, (fun μ => z (p μ)) ∈ Y) (z : Site n) (ν : Fin 4) :
    (τ.permShift p u hu Z hZ).map z ν = τ.map (fun μ => z (p μ)) (p.symm ν) + (u ν : ZMod n') := by
  show ((τ.lift (fun μ => z (p μ)) (p.symm ν) + (τ.v (p.symm ν) + u ν) : ℤ) : ZMod n') = ((τ.lift (fun μ => z (p μ)) (p.symm ν) + τ.v (p.symm ν) : ℤ) : ZMod n') + _
  push_cast
  ring

/-- The bonds of the set are carried to bonds of the image. -/
theorem mem_bondsIn_map {A : Finset (Site n)} {A' : Finset (Site n')} (hA : (A : Set (Site n)) ⊆ Y) (h : A.image τ.map = A') {μ : Fin 4} {x : Site n} (hb : (μ, x) ∈ bondsIn A) :
    (μ, τ.map x) ∈ bondsIn A' := by
  obtain ⟨h1, h2⟩ := mem_bondsIn.1 hb
  refine mem_bondsIn.2 ⟨h ▸ Finset.mem_image_of_mem _ h1, ?_⟩
  change τ.map x + unit n' μ ∈ A'
  rw [← τ.map_add_unit (hA h1) (hA h2)]
  exact h ▸ Finset.mem_image_of_mem _ h2

/-- The interior bonds of the set are carried to interior bonds of the image. -/
theorem mem_innerBondsIn_map {A : Finset (Site n)} {A' : Finset (Site n')} (hA : (A : Set (Site n)) ⊆ Y) (h : A.image τ.map = A') {μ : Fin 4} {x : Site n} (hb : (μ, x) ∈ innerBondsIn A) :
    (μ, τ.map x) ∈ innerBondsIn A' := by
  have hm : ∀ {y}, y ∈ A → τ.map y ∈ A' := fun hy => h ▸ Finset.mem_image_of_mem _ hy
  -- the corners of a plaquette of the set
  have hp : ∀ {y : Site n} {ν : Fin 4}, plaqCorners y ν μ ⊆ A → plaqCorners (τ.map y) ν μ ⊆ A' := fun {y ν} hy => by
    obtain ⟨a1, a2, a3, a4⟩ := plaqCorners_subset_iff.1 hy
    have e2 := τ.map_add_unit (hA a1) (hA a2)
    have e3 := τ.map_add_unit (hA a1) (hA a3)
    have e4 := τ.map_add_unit (hA a2) (hA a4)
    exact plaqCorners_subset_iff.2 ⟨hm a1, e2 ▸ hm a2, e3 ▸ hm a3, by rw [← e2, ← e4]; exact hm a4⟩
  refine mem_innerBondsIn.2 fun ν hν => ?_
  obtain ⟨h1, h2⟩ := mem_innerBondsIn.1 hb ν hν
  have e : τ.map x - unit n' ν = τ.map (x - unit n ν) := by
    obtain ⟨a1, a2, -, -⟩ := plaqCorners_subset_iff.1 h2
    have h3 := τ.map_add_unit (hA a1) (hA a2)
    rw [sub_add_cancel] at h3
    exact sub_eq_iff_eq_add.2 h3
  refine ⟨hp h1, ?_⟩
  show plaqCorners (τ.map x - unit n' ν) ν μ ⊆ A'
  rw [e]
  exact hp h2

variable {τ}

/-- The gauge transforms of corresponding pairs correspond, for the pullback of the gauge transformation. -/
theorem Corr.gauge {A : Finset (Site n)} {A' : Finset (Site n')} (hA : (A : Set (Site n)) ⊆ Y) {q : PairOn N A} {q' : PairOn N A'} (h : τ.Corr q q')
    (u' : Site n' → (Matrix (Fin N) (Fin N) ℂ)ˣ) : τ.Corr (q.gauge fun x => u' (τ.map x)) (q'.gauge u') := by
  intro μ x hb hb'
  obtain ⟨h1, h2⟩ := h μ x hb hb'
  obtain ⟨b1, b2⟩ := mem_bondsIn.1 hb
  have e : u' (τ.map (x + unit n μ)) = u' (τ.map x + unit n' μ) := congrArg u' (τ.map_add_unit (hA b1) (hA b2))
  refine ⟨?_, ?_⟩
  · change u' (τ.map x) * q'.U _ * (u' (τ.map x + unit n' μ))⁻¹ = u' (τ.map x) * q.U _ * (u' (τ.map (x + unit n μ)))⁻¹
    rw [h1, e]
  · exact congrArg (Ad (u' (τ.map x))) h2

/-- A pair which corresponds to a real pair is real at the interior bonds. -/
theorem Corr.isRealInner {G : GaugeGroup N} {A : Finset (Site n)} {A' : Finset (Site n')} (hA : (A : Set (Site n)) ⊆ Y) (hAA : A.image τ.map = A') {q : PairOn N A} {q' : PairOn N A'}
    (h : τ.Corr q q') (hq : q'.IsRealInner G) : q.IsRealInner G := by
  obtain ⟨q₀, h0, hU, hJ⟩ := hq
  refine ⟨⟨q.U, fun b => if b.1 ∈ innerBondsIn A then q.J b else 0⟩, fun b => ⟨?_, ?_⟩, rfl, fun b hb => (ite_eq_left hb).symm⟩
  · have hb' := τ.mem_bondsIn_map hA hAA b.2
    show q.U b ∈ G.carrier
    rw [show q.U b = q'.U ⟨_, hb'⟩ from (h b.1.1 b.1.2 b.2 hb').1.symm, hU]
    exact (h0 _).1
  · show (if b.1 ∈ innerBondsIn A then q.J b else 0) ∈ G.lie
    split_ifs with hi
    · have hb' := τ.mem_bondsIn_map hA hAA b.2
      rw [show q.J b = q'.J ⟨_, hb'⟩ from (h b.1.1 b.1.2 b.2 hb').2.symm, hJ _ (τ.mem_innerBondsIn_map hA hAA hi)]
      exact (h0 _).2
    · exact G.zero_mem_lie

end LocalShift

/-! ### The invariant domains -/

variable {G : GaugeGroup N} {π ρ : CubeGrid n} {π' ρ' : CubeGrid n'}

/-- **The invariant domains correspond along a shift**, if the sets of which they are formed do. -/
theorem coreDomain_shift (hn : 3 ≤ n) (hρ : ρ'.side = ρ.side) {Dat : (X : Finset π.Idx) → Set (PairOn N (termSites π 0 X))} {Dat' : (X : Finset π'.Idx) → Set (PairOn N (termSites π' 0 X))}
    (hD : ∀ X ∈ domains π.num, ∀ X' ∈ domains π'.num, ∀ τ : LocalShift n n' ρ.side (termSites π 0 X), (π.unionSites X).image τ.map = π'.unionSites X' →
      ∀ (q : PairOn N (termSites π 0 X)) (q' : PairOn N (termSites π' 0 X')), τ.Corr q q' → q ∈ Dat X → q' ∈ Dat' X')
    {X : Finset π.Idx} (hX : X ∈ domains π.num) {X' : Finset π'.Idx} (hX' : X' ∈ domains π'.num) (τ : LocalShift n n' ρ.side (termSites π 0 X))
    (hτ : (π.unionSites X).image τ.map = π'.unionSites X') {q : PairOn N (termSites π 0 X)} {q' : PairOn N (termSites π' 0 X')} (hqq : τ.Corr q q')
    (hq : q ∈ RTermFamily.coreDomain ρ G 0 Dat X) : q' ∈ RTermFamily.coreDomain ρ' G 0 Dat' X' := by
  refine ⟨fun u' hu' => hD X hX X' hX' τ hτ _ _ (hqq.gauge subset_rfl u') (hq.1 _ fun x => hu' _), fun h hh hc Y' hY' e' u' hu' => ?_⟩
  -- the permutation of the first torus
  obtain ⟨hsg, h₂, hh₂⟩ := hh
  let k : LatticeSymm π.num := ⟨h.perm, fun _ => true, 0⟩
  have hk : k ∈ π.gridSymms ρ := ⟨fun _ => rfl, ⟨h.perm, fun _ => true, 0⟩, by
    have e1 : ρ.centre 0 = 0 := funext fun _ => blockCtr_zero
    have e2 : π.centre 0 = 0 := funext fun _ => blockCtr_zero
    show (⟨h.perm, fun _ => true, ρ.centre 0⟩ : LatticeSymm _) = ⟨h.perm, fun _ => true, π.centre 0⟩
    rw [e1, e2]⟩
  have hkc : IsCarried G k q := hc.imp (fun h1 => ⟨h1.1, τ.fitsHalfTorus hn subset_rfl⟩) fun h1 => ⟨hqq.isRealInner subset_rfl hτ h1.1, .inr rfl⟩
  have h3 := hq.2 k hk hkc _ rfl (termSites_image 0 k X) (fun x => u' (τ.map x)) fun x => hu' _
  have hks : ∀ x ν, (π.liftSymm k).site x ν = x (h.perm.symm ν) := fun x ν => by
    show (if true then (1 : ZMod _) else -1) * x (h.perm.symm ν) + blockCtr _ (0 : ZMod _) = _
    rw [blockCtr_zero, add_zero, ite_eq_left rfl, one_mul]
  have hhs : ∀ y ν, (π'.liftSymm h).site y ν = y (h.perm.symm ν) + ρ'.centre h₂.shift ν := fun y ν => by
    have e1 : (π'.liftSymm h).shift = ρ'.centre h₂.shift := (congrArg LatticeSymm.shift hh₂).symm
    show (if h.sign (h.perm.symm ν) then (1 : ZMod _) else -1) * y (h.perm.symm ν) + (π'.liftSymm h).shift ν = _
    rw [e1, hsg, ite_eq_left rfl, one_mul]
  have hinv : ∀ x, (fun μ => (π.liftSymm k).site x (h.perm μ)) = x := fun x => funext fun μ => (hks x _).trans (congrArg x (h.perm.symm_apply_apply μ))
  have hYX : ∀ z ∈ (termSites π 0 (X.image k.site) : Set (Site n)), (fun μ => z (h.perm μ)) ∈ (termSites π 0 X : Set (Site n)) := fun z hz => by
    rw [termSites_image 0 k X] at hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    rw [hinv x]; exact hx
  let L := τ.permShift h.perm (fun ν => ((ρ'.side * (h₂.shift ν).val : ℕ) : ℤ)) (fun μ => by rw [← hρ]; exact Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)) _ hYX
  have hL : ∀ x, L.map ((π.liftSymm k).site x) = (π'.liftSymm h).site (τ.map x) := fun x => funext fun ν => by
    refine (τ.permShift_map h.perm _ _ _ hYX _ ν).trans ?_
    rw [hinv x, hhs, Int.cast_natCast]
    rfl
  have hYd : X.image k.site ∈ domains π.num := mem_domains.2 ((k.cubeMap.isConn_image (Finset.subset_univ X)).2 (mem_domains.1 hX))
  have hYd' : Y' ∈ domains π'.num := mem_domains.2 (hY' ▸ (h.cubeMap.isConn_image (Finset.subset_univ X')).2 (mem_domains.1 hX'))
  have himg : (π.unionSites (X.image k.site)).image L.map = π'.unionSites Y' := by
    have e1 : π'.unionSites Y' = (π'.unionSites X').image (π'.liftSymm h).site := (congrArg _ hY').trans (CubeGrid.unionSites_image_site h X')
    rw [e1, CubeGrid.unionSites_image_site, ← hτ, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => hL x
  refine hD _ hYd _ hYd' L himg _ _ ?_ h3
  have hqu := hqq.gauge subset_rfl u'
  intro μ z hz hz'
  -- the preimages of corresponding bonds correspond
  have hzB : z ∈ (termSites π 0 X).image (π.liftSymm k).site := termSites_image 0 k X ▸ (mem_bondsIn.1 hz).1
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hzB
  have e1 : (π.liftSymm k).preBond (μ, (π.liftSymm k).site x) = (h.perm.symm μ, x) := by
    unfold LatticeSymm.preBond
    refine (ite_eq_left (show (π.liftSymm k).sign _ = true from rfl)).trans (Prod.ext rfl ?_)
    exact LatticeSymm.invSite_site _ x
  have e2 : (π'.liftSymm h).preBond (μ, L.map ((π.liftSymm k).site x)) = (h.perm.symm μ, τ.map x) := by
    unfold LatticeSymm.preBond
    refine (ite_eq_left (show (π'.liftSymm h).sign _ = true from hsg _)).trans (Prod.ext rfl ?_)
    exact (congrArg _ (hL x)).trans (LatticeSymm.invSite_site _ _)
  have b1 : (h.perm.symm μ, x) ∈ bondsIn (termSites π 0 X) := e1 ▸ (PairOn.preBondIn (π.liftSymm k) (termSites_image 0 k X) ⟨_, hz⟩).2
  have b2 : (h.perm.symm μ, τ.map x) ∈ bondsIn (termSites π' 0 X') := e2 ▸ (PairOn.preBondIn (π'.liftSymm h) e' ⟨_, hz'⟩).2
  have c1 : PairOn.preBondIn (π.liftSymm k) (termSites_image 0 k X) ⟨_, hz⟩ = ⟨_, b1⟩ := Subtype.ext e1
  have c2 : PairOn.preBondIn (π'.liftSymm h) e' ⟨_, hz'⟩ = ⟨_, b2⟩ := Subtype.ext e2
  obtain ⟨g1, g2⟩ := hqu _ x b1 b2
  constructor
  · refine ((PairOn.transport_U _ _).trans (ite_eq_left (show (π'.liftSymm h).sign _ = true from hsg _))).trans
      (Eq.trans ?_ ((PairOn.transport_U _ _).trans (ite_eq_left (show (π.liftSymm k).sign _ = true from rfl))).symm)
    rw [c1, c2]; exact g1
  · refine ((PairOn.transport_J _ _).trans (ite_eq_left (show (π'.liftSymm h).sign _ = true from hsg _))).trans
      (Eq.trans ?_ ((PairOn.transport_J _ _).trans (ite_eq_left (show (π.liftSymm k).sign _ = true from rfl))).symm)
    rw [c1, c2]; exact g2

/-- **The real parts of the terms formed at the pairs of the sets `Dat X` agree on two tori**, if these sets are carried in both directions and the functions agree. -/
theorem RTermFamily.realPart_agrees (hn : 3 ≤ n) (hn' : 3 ≤ n') (hρ : ρ'.side = ρ.side) {Dat : (X : Finset π.Idx) → Set (PairOn N (termSites π 0 X))}
    {Dat' : (X : Finset π'.Idx) → Set (PairOn N (termSites π' 0 X))} {val : (X : Finset π.Idx) → PairOn N (termSites π 0 X) → ℂ} {val' : (X : Finset π'.Idx) → PairOn N (termSites π' 0 X) → ℂ}
    (hD : ∀ X ∈ domains π.num, ∀ X' ∈ domains π'.num, ∀ τ : LocalShift n n' ρ.side (termSites π 0 X), (π.unionSites X).image τ.map = π'.unionSites X' →
      ∀ (q : PairOn N (termSites π 0 X)) (q' : PairOn N (termSites π' 0 X')), τ.Corr q q' → q ∈ Dat X → q' ∈ Dat' X' ∧ val' X' q' = val X q)
    (hD' : ∀ X' ∈ domains π'.num, ∀ X ∈ domains π.num, ∀ τ : LocalShift n' n ρ'.side (termSites π' 0 X'), (π'.unionSites X').image τ.map = π.unionSites X →
      ∀ (q' : PairOn N (termSites π' 0 X')) (q : PairOn N (termSites π 0 X)), τ.Corr q' q → q' ∈ Dat' X' → q ∈ Dat X) :
    (RTermFamily.ofRead ρ G 0 Dat val).realPart.Agrees (RTermFamily.ofRead ρ' G 0 Dat' val').realPart ρ.side where
  width := rfl
  agree X hX X' hX' τ hτ q q' hqq := by
    have hto : ∀ {p : PairOn N (termSites π 0 X)} {p' : PairOn N (termSites π' 0 X')}, τ.Corr p p' → p ∈ RTermFamily.coreDomain ρ G 0 Dat X →
        p' ∈ RTermFamily.coreDomain ρ' G 0 Dat' X' := fun hpp hp => coreDomain_shift hn hρ (fun X hX X' hX' τ hτ q q' h1 h2 => (hD X hX X' hX' τ hτ q q' h1 h2).1) hX hX' τ hτ hpp hp
    have hfrom : ∀ {p : PairOn N (termSites π 0 X)} {p' : PairOn N (termSites π' 0 X')}, τ.Corr p p' → p' ∈ RTermFamily.coreDomain ρ' G 0 Dat' X' →
        p ∈ RTermFamily.coreDomain ρ G 0 Dat X := fun {p p'} hpp hp => by
      have hset : (termSites π' 0 X' : Set (Site n')) ⊆ τ.map '' (termSites π 0 X : Set (Site n)) := fun y hy => by
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (hτ.symm ▸ (Finset.mem_coe.1 hy) : y ∈ (π.unionSites X).image τ.map)
        exact ⟨x, hx, e⟩
      refine coreDomain_shift hn' hρ.symm hD' hX' hX (τ.symm.restrict hset (dvd_of_eq hρ)) (τ.symm_image subset_rfl hτ) (fun μ y hb hb' => ?_) hp
      obtain ⟨x, hx, rfl⟩ := hset (Finset.mem_coe.2 (mem_bondsIn.1 hb).1)
      have e : (τ.symm.restrict hset (dvd_of_eq hρ)).map (τ.map x) = x := τ.symm_map hx
      have key : ∀ z (_ : z = x) (hz : (μ, z) ∈ bondsIn (termSites π 0 X)), p.U ⟨(μ, z), hz⟩ = p'.U ⟨(μ, τ.map x), hb⟩ ∧ p.J ⟨(μ, z), hz⟩ = p'.J ⟨(μ, τ.map x), hb⟩ := by
        rintro _ rfl hz
        exact ⟨(hpp μ _ hz hb).1.symm, (hpp μ _ hz hb).2.symm⟩
      exact key _ e hb'
    have hval : ∀ {p : PairOn N (termSites π 0 X)} {p' : PairOn N (termSites π' 0 X')}, τ.Corr p p' → p ∈ RTermFamily.coreDomain ρ G 0 Dat X →
        (RTermFamily.ofRead ρ' G 0 Dat' val').toFun X' p' = (RTermFamily.ofRead ρ G 0 Dat val).toFun X p := fun {p p'} hpp hp =>
      (RTermFamily.ofRead_apply (hto hpp hp)).trans (((hD X hX X' hX' τ hτ p p' hpp (RTermFamily.coreDomain_subset X hp)).2).trans (RTermFamily.ofRead_apply hp).symm)
    refine ⟨⟨fun h => ⟨hto hqq h.1, hto hqq.conj h.2⟩, fun h => ⟨hfrom hqq h.1, hfrom hqq.conj h.2⟩⟩, fun h => ?_⟩
    exact congrArg₂ (fun a b : ℂ => 1 / 2 * (a + star b)) (hval hqq h.1) (hval hqq.conj h.2)

end CoreLean.WilsonLoop

end
