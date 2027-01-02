module

public import CoreLean.WilsonLoop.Cluster.PairRootBound
public import CoreLean.WilsonLoop.Proof.PairedCovers

/-!
# Successive covers from a pair of gases at each root

## Main statements

* `TorusGasSequence.RootPairReading.exists_hasSum_mul_exp` bounds the sum of pair norms at
  one cover and traversal, weighted by the exponential of the additive polymer cost
  ([WL] `eq:root-bound-pair`). The pair norm in `eq:pair-norm` uses `s = ι_{T,k+1}/(16 M)`.
* `TorusGasSequence.RootPairReading.exists_hasSum_pairNorm_mul_exp` gives the same bound
  for any cluster cost dominated by the additive cost on the compared clusters at the traversal.
* `TorusGasSequence.controlled_of_root_pair_readings` proves the comparison of [WL]
  `prop:torus-consistency`(i) on the successive covers of (ii) from estimates on polymers.
  At each cover and traversal one can use a different pair of reference gases, for instance
  those of a square through the traversal and its lift.

## Implementation notes

The clusters compared at a traversal are read injectively as multisets in the first gas.
On this image each multiset has a well-defined partner, even when the map of its polymers
depends on the whole cluster. Only the polymers of that multiset need to satisfy the pair
estimate, but the same majorant must work for all the clusters at the traversal.

We mark the traversal by a single position and use the unmarked case of the root bound for
pairs. The additive cost sums `d` over the reading with multiplicity. Setting both the polymer
and cluster costs to zero gives the unweighted sum needed in `eq:torus-comparison`. The cost
`D` in the root bound on each torus still controls the two tails.

## References

* [WL] `lem:locality`(i), `eq:pair-norm`, `lem:pair-norm`, `eq:kp-condition`,
  `eq:root-bound-pair`, `eq:network-diameter`, `eq:torus-margin`, `prop:torus-consistency`.
-/

public section

universe u v w

namespace CoreLean.WilsonLoop

variable {K : Type v} {ι : Type w}

/-- Reading the compared clusters `B` at one cover and root in a pair of gases
([WL] `prop:torus-consistency`, `eq:root-bound-pair`). The rooted readings, weight identities
and partner maps are assumed here (expected from `lem:locality`(i)), as is the common activity
bound (expected from `prop:torus-consistency`(iii)). Only the clusters in `B` are constrained. -/
structure TorusGasSequence.RootPairReading (S : TorusGasSequence.{u} K ι)
    (m : ℕ) (B : Set K) {Q Q' : Type*} (G : HardCoreGas Q) (G' : HardCoreGas Q')
    (rooted : Set Q) (s : ℝ) (hbar : Q → ℝ) where
  /-- Read a cluster as a multiset of polymers in the first gas. -/
  read : K → Multiset Q
  /-- The map to the second gas may depend on the whole cluster. -/
  partner : K → Q → Q'
  /-- Each compared cluster contains a polymer at the root. -/
  pos : ∀ Γ ∈ B, ∃ q ∈ read Γ, q ∈ rooted
  /-- Compared clusters have distinct readings, so their weights are counted only once. -/
  injOn : Set.InjOn read B
  /-- The first gas gives the weight on cover `m`. -/
  weight : ∀ Γ ∈ B, S.torusWeight m Γ = G.clusterWeight (read Γ)
  /-- The partner multiset gives the weight on cover `m + 1`. -/
  weight_succ : ∀ Γ ∈ B, S.torusWeight (m + 1) Γ = G'.clusterWeight ((read Γ).map (partner Γ))
  /-- On each reading the partner map identifies the incompatibility graphs. -/
  isPartnerOn : ∀ Γ ∈ B, G.IsPartnerOn G' (partner Γ) (read Γ)
  /-- The same majorant bounds the activity pairs for all compared clusters at this root. -/
  pair_le : ∀ Γ ∈ B, ∀ q ∈ read Γ,
    pairNorm ℂ (NNReal.mk (Real.exp s) (Real.exp_pos _).le)
      (G.activity q, G'.activity (partner Γ q)) ≤ hbar q

/-- **The root bound for pairs of compared clusters, with the exponential** ([WL]
`eq:root-bound-pair`). Let the clusters of `A` at the position `b` be read in two gases, with a
majorant `w` of the activity pairs in the norm `N` of `eq:pair-norm`. If `w e^d` satisfies the
condition of Kotecký and Preiss with `a`, and the sum of `w e^{a + d}` over the polymers in `U`
is at most `C`, then

`Σ_{Γ ∈ A : b ∈ J_Γ} N(Φ(Γ; T_m), Φ(Γ; T_{m+1})) e^{d(Γ)} ≤ C`,

the series converging, where `d(Γ)` is the sum of `d` over the reading of `Γ`, with multiplicity.
The cost `d` may have any sign. Only the compared clusters at `b` are summed.

For `eq:root-bound-pair` one takes `a = d = a°`, `C = C_{S'} 𝔞_{k+1}` and
`s = ι_{T,k+1}/(16 M)` in `eq:pair-norm`. The application must identify `d(Γ)` with `a°(Γ)`.
For a cluster cost bounded above by `d(Γ)`, see
`TorusGasSequence.RootPairReading.exists_hasSum_pairNorm_mul_exp`.

Both forms assume the following inputs.
* The reading of the clusters in the two gases (expected from `lem:locality`(i)) and the
  common majorant `w` in it (expected from `prop:torus-consistency`(iii)).
* The condition `hKP` (expected from `eq:kp-condition` for the pairs).
* The rooted polymer bounds `hN` and `hC` (expected from `prop:torus-consistency`(iii), as in the
  first bound of `eq:root-bound`). -/
theorem TorusGasSequence.RootPairReading.exists_hasSum_mul_exp
    {Q Q' : Type*} {S : TorusGasSequence.{u} K ι} {m : ℕ} {b : ι} {A : Set K}
    {G : HardCoreGas Q} {G' : HardCoreGas Q'} {U : Set Q} {s C : ℝ} {w a d : Q → ℝ}
    (r : S.RootPairReading m {Γ | Γ ∈ A ∧ b ∈ S.positions Γ} G G' U s w)
    (hw : ∀ q, 0 ≤ w q) (hKP : G.KP (fun q ↦ w q * Real.exp (d q)) a)
    (hN : Summable fun q : U ↦ w q * Real.exp (a q + d q))
    (hC : ∑' q : U, w q * Real.exp (a q + d q) ≤ C) :
    ∃ z ≤ C, HasSum (fun Γ : {Γ | Γ ∈ A ∧ b ∈ S.positions Γ} ↦
      pairNorm ℂ (NNReal.mk (Real.exp s) (Real.exp_pos _).le)
        (S.torusWeight m Γ, S.torusWeight (m + 1) Γ) *
        Real.exp (((r.read Γ).map d).sum)) z := by
  classical
  -- Extend the partner to all multisets. Only its values on the image will be used.
  let B := {Γ | Γ ∈ A ∧ b ∈ S.positions Γ}
  let lift := Function.extend (B.domRestrict r.read)
    (fun Γ : B ↦ (r.read Γ).map (r.partner Γ)) 0
  have hlift (Γ : K) (hΓ : Γ ∈ B) :
      lift (r.read Γ) = (r.read Γ).map (r.partner Γ) :=
    r.injOn.injective.extend_apply _ _ ⟨Γ, hΓ⟩
  -- The only position belongs exactly to the polymers at the chosen root.
  let J (q : Q) := Finset.univ.filter fun _ : Unit ↦ q ∈ U
  have hJ (i : Unit) : {q | i ∈ J q} = U := by
    ext q
    simp only [Set.mem_ofPred, J, Finset.mem_filter, Finset.mem_univ, true_and]
  -- Apply the root bound for pairs on the image, with no marked polymers.
  let R := NNReal.mk (Real.exp s) (Real.exp_pos _).le
  let T := r.read '' B
  have hroot := (G.rootBounded_pair_of_KP_of_isPartnerOn G' J T lift R ∅ (C := C) zero_lt_one
    hw (by
      rintro _ ⟨Γ, hΓ, rfl⟩
      refine ⟨r.partner Γ, hlift Γ hΓ, r.isPartnerOn Γ hΓ, r.pair_le Γ hΓ, ?_⟩
      simp) hKP
    (fun i ↦ by rwa [hJ i]) (fun i ↦ by rwa [hJ i])).1
  -- Transfer the bound back to the compared clusters at the root.
  refine ClusterGas.exists_hasSum_pairNorm_mul_exp_of_rootBounded (𝕜 := ℂ) S.positions
    (S.torusWeight m) (S.torusWeight (m + 1)) b A hroot () r.read r.injOn ?_ ?_
  · intro Γ hΓ hb
    apply G.mem_toClusterGas_positions.mpr
    simpa only [J, Finset.mem_filter, Finset.mem_univ, true_and] using r.pos Γ ⟨hΓ, hb⟩
  · intro Γ hΓ hb
    have hB : Γ ∈ B := ⟨hΓ, hb⟩
    have hmem : r.read Γ ∈ T := ⟨Γ, hB, rfl⟩
    dsimp only
    rw [Set.indicator_of_mem hmem, hlift Γ hB, r.weight Γ hB, r.weight_succ Γ hB,
      Real.norm_of_nonneg (apply_nonneg _ _)]

/-- **The root bound for pairs with a dominated cluster cost** ([WL] `eq:root-bound-pair`).
Under the same reading and polymer hypotheses as `exists_hasSum_mul_exp`, the sum of pair
norms weighted by `exp (D Γ)` converges and is at most `C`. The cost `D` need only be bounded
by the sum of `d` with multiplicity on the compared clusters at `b`. Both costs may have
either sign. The source takes equality. -/
theorem TorusGasSequence.RootPairReading.exists_hasSum_pairNorm_mul_exp
    {Q Q' : Type*} {S : TorusGasSequence.{u} K ι} {m : ℕ} {b : ι} {A : Set K}
    {G : HardCoreGas Q} {G' : HardCoreGas Q'} {U : Set Q} {s C : ℝ} {w a d : Q → ℝ}
    (r : S.RootPairReading m {Γ | Γ ∈ A ∧ b ∈ S.positions Γ} G G' U s w)
    (hw : ∀ q, 0 ≤ w q) (hKP : G.KP (fun q ↦ w q * Real.exp (d q)) a)
    (hN : Summable fun q : U ↦ w q * Real.exp (a q + d q))
    (hC : ∑' q : U, w q * Real.exp (a q + d q) ≤ C)
    (D : K → ℝ) (hD : ∀ Γ ∈ A, b ∈ S.positions Γ → D Γ ≤ ((r.read Γ).map d).sum) :
    ∃ z ≤ C, HasSum (fun Γ : {Γ | Γ ∈ A ∧ b ∈ S.positions Γ} ↦
      pairNorm ℂ (NNReal.mk (Real.exp s) (Real.exp_pos _).le)
        (S.torusWeight m Γ, S.torusWeight (m + 1) Γ) *
        Real.exp (D Γ)) z := by
  obtain ⟨z, hz, hs⟩ := r.exists_hasSum_mul_exp hw hKP hN hC
  have hpair (Γ : {Γ | Γ ∈ A ∧ b ∈ S.positions Γ}) :
      0 ≤ pairNorm ℂ (NNReal.mk (Real.exp s) (Real.exp_pos _).le)
        (S.torusWeight m Γ, S.torusWeight (m + 1) Γ) := apply_nonneg _ _
  have hle (Γ : {Γ | Γ ∈ A ∧ b ∈ S.positions Γ}) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hD Γ Γ.2.1 Γ.2.2)) (hpair Γ)
  have hsum := hs.summable.of_nonneg_of_le
    (fun Γ ↦ mul_nonneg (hpair Γ) (Real.exp_pos (D Γ)).le) hle
  exact ⟨_, (hsum.tsum_le_tsum hle hs.summable).trans (hs.tsum_eq.le.trans hz), hsum.hasSum⟩

/-- **Control of successive covers from pairs of activities** ([WL]
`prop:torus-consistency`(i)–(ii), `eq:torus-comparison`). At each cover `m` and root `b`,
suppose the compared clusters in `A m b` at `b` can be read in two gases. A common bound
`hbar m b` on the activity pairs in the norm of `eq:pair-norm`, satisfying the condition
of Kotecký and Preiss and the rooted polymer bound, gives a sum of pair norms at most
`C` there. Together with the two tails this gives control with errors `3 C exp (-x L^m)`.

For the reference gases of [WL] the application still needs the following inputs.
* The uniform root bound `hg` is assumed here (expected from `eq:root-bound`).
* The lower bounds `hx` and `hs` are assumed here (expected from `eq:torus-margin-bound`
  and `eq:torus-margin`). The cost `hcost` outside the comparison is assumed here
  (expected from `eq:network-diameter` and `lem:torus-condition`).
* The rooted readings, weight identities and local injections preserving incompatibility
  are assumed here (expected from `lem:locality`(i)).
* The majorant `hh`, the bound `pair_le` in the reading and the estimates `hN`, `hNC` are
  assumed here (expected from `prop:torus-consistency`(iii)). The condition `hKP` on it is
  assumed here (expected from `eq:kp-condition` for the pairs). -/
theorem TorusGasSequence.controlled_of_root_pair_readings
    (S : TorusGasSequence.{u} K ι) {Q Q' : ℕ → ι → Type*}
    (G : ∀ m b, HardCoreGas (Q m b)) (G' : ∀ m b, HardCoreGas (Q' m b))
    (rooted : ∀ m b, Set (Q m b)) (A : ℕ → ι → Set K) (s : ℕ → ℝ) {hbar a : ∀ m b, Q m b → ℝ}
    {D : K → ℝ} {C x L : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (hg : S.RootBounded D C)
    (hx : 1 ≤ x) (hL : 2 ≤ L) (hs : ∀ m, x * L ^ m ≤ s m)
    (hcost : ∀ m b Γ, Γ ∉ A m b → b ∈ S.positions Γ →
      S.torusWeight m Γ ≠ 0 ∨ S.torusWeight (m + 1) Γ ≠ 0 → x * L ^ m ≤ D Γ)
    (hh : ∀ m b q, 0 ≤ hbar m b q)
    (hKP : ∀ m b, (G m b).KP (hbar m b) (a m b))
    (hN : ∀ m b, Summable fun q : rooted m b ↦ hbar m b q * Real.exp (a m b q))
    (hNC : ∀ m b, ∑' q : rooted m b, hbar m b q * Real.exp (a m b q) ≤ C)
    (reading : ∀ m b, S.RootPairReading m {Γ | Γ ∈ A m b ∧ b ∈ S.positions Γ}
      (G m b) (G' m b) (rooted m b) (s m) (hbar m b)) :
    S.Controlled (fun m ↦ 3 * C * Real.exp (-(x * L ^ m))) D C := by
  refine S.controlled_of_pair_bounds A s hD hC hg hx hL hs hcost fun m b ↦ ?_
  -- Both costs vanish in the comparison. The tails still use D.
  simpa only [Real.exp_zero, mul_one] using (reading m b).exists_hasSum_pairNorm_mul_exp
    (d := fun _ ↦ 0) (a := a m b) (hh m b)
    (by simpa using hKP m b) (by simpa using hN m b) (by simpa using hNC m b)
    (fun _ ↦ 0) (by simp)

/-- The control of successive covers in [WL] `prop:torus-consistency`(i)–(ii) with the fields
of each `RootPairReading` supplied separately. -/
@[deprecated TorusGasSequence.controlled_of_root_pair_readings +typeChanged (since := "2027-01-01")]
theorem TorusGasSequence.controlled_of_root_pairs (S : TorusGasSequence.{u} K ι)
    {Q Q' : ℕ → ι → Type*}
    (G : ∀ m b, HardCoreGas (Q m b)) (G' : ∀ m b, HardCoreGas (Q' m b))
    (rooted : ∀ m b, Set (Q m b)) (A : ℕ → ι → Set K) (read : ∀ m b, K → Multiset (Q m b))
    (j : ∀ m b, K → Q m b → Q' m b) (s : ℕ → ℝ) {hbar a : ∀ m b, Q m b → ℝ}
    {D : K → ℝ} {C x L : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (hg : S.RootBounded D C)
    (hx : 1 ≤ x) (hL : 2 ≤ L) (hs : ∀ m, x * L ^ m ≤ s m)
    (hcost : ∀ m b Γ, Γ ∉ A m b → b ∈ S.positions Γ →
      S.torusWeight m Γ ≠ 0 ∨ S.torusWeight (m + 1) Γ ≠ 0 → x * L ^ m ≤ D Γ)
    (hh : ∀ m b q, 0 ≤ hbar m b q)
    (hKP : ∀ m b, (G m b).KP (hbar m b) (a m b))
    (hN : ∀ m b, Summable fun q : rooted m b ↦ hbar m b q * Real.exp (a m b q))
    (hNC : ∀ m b, ∑' q : rooted m b, hbar m b q * Real.exp (a m b q) ≤ C)
    (hpos : ∀ m b, ∀ Γ ∈ A m b, b ∈ S.positions Γ → ∃ q ∈ read m b Γ, q ∈ rooted m b)
    (hinj : ∀ m b, Set.InjOn (read m b) {Γ | Γ ∈ A m b ∧ b ∈ S.positions Γ})
    (hw : ∀ m b, ∀ Γ ∈ A m b, b ∈ S.positions Γ →
      S.torusWeight m Γ = (G m b).clusterWeight (read m b Γ))
    (hw' : ∀ m b, ∀ Γ ∈ A m b, b ∈ S.positions Γ →
      S.torusWeight (m + 1) Γ = (G' m b).clusterWeight ((read m b Γ).map (j m b Γ)))
    (hj : ∀ m b, ∀ Γ ∈ A m b, b ∈ S.positions Γ → Set.InjOn (j m b Γ) {q | q ∈ read m b Γ})
    (hi : ∀ m b, ∀ Γ ∈ A m b, b ∈ S.positions Γ →
      (G m b).SameIncompatibilityOn (G' m b) (j m b Γ) (read m b Γ))
    (hpair : ∀ m b, ∀ Γ ∈ A m b, b ∈ S.positions Γ → ∀ q ∈ read m b Γ,
      pairNorm ℂ (NNReal.mk (Real.exp (s m)) (Real.exp_pos _).le)
        ((G m b).activity q, (G' m b).activity (j m b Γ q)) ≤ hbar m b q) :
    S.Controlled (fun m ↦ 3 * C * Real.exp (-(x * L ^ m))) D C :=
  S.controlled_of_root_pair_readings G G' rooted A s hD hC hg hx hL hs hcost hh hKP hN hNC
    fun m b ↦ {
      read := read m b
      partner := j m b
      pos := fun Γ h ↦ hpos m b Γ h.1 h.2
      injOn := hinj m b
      weight := fun Γ h ↦ hw m b Γ h.1 h.2
      weight_succ := fun Γ h ↦ hw' m b Γ h.1 h.2
      isPartnerOn := fun Γ h ↦ ⟨hj m b Γ h.1 h.2, hi m b Γ h.1 h.2⟩
      pair_le := fun Γ h ↦ hpair m b Γ h.1 h.2 }

end CoreLean.WilsonLoop
