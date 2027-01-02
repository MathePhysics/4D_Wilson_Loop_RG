module

public import CoreLean.WilsonLoop.Core.OneRunTransfer
public import CoreLean.WilsonLoop.Core.ScalarDefect
import CoreLean.GridRDtrans
import CoreLean.LAJRD3
import CoreLean.MW2e3
import CoreLean.RelativeAverageRef
import CoreLean.SA2d
import CoreLean.WilsonLoop.Core.CriticalPathLinear
import CoreLean.WilsonLoop.Core.LayerRegion
import CoreLean.WilsonLoop.Core.OneRunShellNorm
import CoreLean.WilsonLoop.Core.ReblockInvariance
import CoreLean.WilsonLoop.Core.SmallOnTransports
import CoreLean.WilsonLoop.Core.StabilizerCovariance

/-!
# The shell norm of the scalar propagator at a small field near a wide domain

## Main definitions

* `IsUnitaryOn`: a configuration is unitary on the bonds of a set of sites.

## Main statements

* `holderNormOn_cfgX_le_add`: the Hölder numbers of a matrix-valued family with the transports of
  two regular exponential fields differ by at most the supremum of the family.
* `holderNormOn_shellSites_cfgX_le_truncD_add`: the same for a regular field and its truncation to a
  wide Dirichlet domain, on the sites of a shell.
* `holderNormOn_eq_of_eqOn_layerNbhd`: the Hölder numbers of a family supported next to a Dirichlet
  domain read the configuration on the bonds of `layerNbhd` only.
* `shellNorm_cfgX_le_mul_truncD`, `shellNorm_eq_of_eqOn_layerNbhd`: the same for the shell norm of a
  function supported in the domain.
* `exists_shellNorm_Gp_le`: the shell norm of the scalar propagator for every field which is small
  near a wide domain.

## Implementation notes

The operators of a Dirichlet domain read the field on the bonds that start next to the domain. The
Hölder quotients read it also along shortest paths which leave this set, so the truncation of the
field to the neighbourhood of the domain changes them. The two Hölder steps are stated for a family
of matrix-valued functions with any finite index set, so that they apply to the gradients of
functions and of one-forms.

The estimate at a regular field needs unitary transports. The estimate which is transferred to
small fields has this as a hypothesis, on the bonds of `layerNbhd`, where `IsSmallNear` gives it.

## References

[WL] `eq:shell-norm`, Core `thm:propagators`(iii), (v), `lem:holder-transports`,
`lem:cube-small-field`, Supplement `prop:data-operators`, `def:two-local-sequences`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators SmallFieldBlocks SFBox SFBox.SeqDomBox
  SFBounds Transports WalkLocal RetainedSmallField PairConcrete

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)

/-! ### The transports of regular exponential fields -/

section Regular

variable {S : SeqDom} {B B' : Form1 N (SequenceAverages.N0 S)} {b : ℝ}

/-- The number of a regular field is nonnegative (Core `eq:regular-complex`). -/
private theorem nonneg_of_regField (hB : RegField S B b) : 0 ≤ b := by
  have h := hB.hA 0 0 0 (by rw [S.Ω_zero]; trivial) (by rw [S.Ω_zero]; trivial)
  simpa using (norm_nonneg _).trans h

/-- The transport of a regular field `e^{iB}` along a path of length at most `L^j` which starts at
a site of layer at least `j - 1` is close to the identity (Core `lem:transports`, where the path
passes near the domain of index `j`). The path stays in the domain of index `j - 2`. -/
theorem norm_Ad_hol_cfgX_sub_le (hB : RegField S B b) (hb : 32 * (S.L : ℝ) ^ 2 * b ≤ 1)
    (hRM : S.L ^ 2 ≤ S.R * S.L ^ S.mM) {j : ℕ} {x : Fine[S]} (hj : j ≤ S.toDomSeq.sc x + 1)
    {γ : List (Bond (SequenceAverages.N0 S))} (hγ : IsPath x γ) (hlen : γ.length ≤ S.L ^ j)
    (Z : Mat) :
    ‖Ad ((cfgX B).hol γ) Z - Z‖ ≤
      12 * (S.L : ℝ) ^ 2 * b * (γ.length / (S.L : ℝ) ^ j) * ‖Z‖ := by
  have hb₀ := nonneg_of_regField hB
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLj : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ hL
  let i := S.toDomSeq.sc x - 1
  have hji : j ≤ i + 2 := by unfold i; omega
  -- The ends of the bonds of the path lie in the domain of index `i`.
  have hmem (e : Fine[S]) (he : Blocks.d1 x e ≤ γ.length) : S.ef e ∈ S.Ω i := by
    rcases Nat.eq_zero_or_pos (S.toDomSeq.sc x) with h₀ | h₀
    · simp [i, h₀, S.Ω_zero]
    refine S.mem_toDomSeq_Ω.1 (mem_prev S.toDomSeq (S.mem_toDomSeq_Ω.2 (S.ef_mem_sc x)) ?_)
    have h : Blocks.dinf e x ≤ S.R * S.L ^ S.mM * S.L ^ i := by
      rw [Blocks.dinf_comm]
      calc
        _ ≤ S.L ^ j := (Blocks.dinf_le_d1 x e).trans (he.trans hlen)
        _ ≤ S.L ^ (2 + i) := Nat.pow_le_pow_right S.Lpos (by omega)
        _ = S.L ^ 2 * S.L ^ i := pow_add _ _ _
        _ ≤ _ := Nat.mul_le_mul_right _ hRM
    rw [toDomSeq_RM, toDomSeq_L]
    exact_mod_cast h
  have hval (μ : Fin 4) (y : Fine[S]) (hy : S.ef y ∈ S.Ω i) (hy' : S.ef (y + unit _ μ) ∈ S.Ω i) :
      ‖B μ y‖ ≤ b * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ j := by
    refine (hB.hA i y μ hy hy').trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) hb₀
  have hbond (t) (ht : t ∈ γ) :
      ‖AverageHolo.Yb RelativeAverage.oneC B t‖ ≤ b * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ j := by
    obtain ⟨h₁, h₂⟩ := path_ends hγ t ht
    have h₁ := hmem _ h₁
    have h₂ := hmem _ h₂
    obtain ⟨y, μ, s⟩ := t
    cases s
    · simpa [AverageHolo.Yb, RelativeAverage.oneC] using
        hval μ (y - unit _ μ) (by simpa [Bond.plus] using h₂) (by simpa using h₁)
    · simpa [AverageHolo.Yb] using hval μ y h₁ (by simpa [Bond.plus] using h₂)
  let G₀ : GaugeGroup N := ⟨⊥, fun U hU ↦ by rw [Subgroup.mem_bot.1 hU]; exact one_mem _⟩
  have hε : b * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ j ≤ 1 / 32 :=
    (div_le_self (by positivity) hLj).trans (by linarith only [hb])
  have hlen' : (γ.length : ℝ) / (S.L : ℝ) ^ j ≤ 1 :=
    (div_le_one (by positivity)).2 (by exact_mod_cast hlen)
  have hd : 6 * (γ.length : ℝ) * (b * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ j) ≤ 1 / 2 := by
    calc
      _ = 6 * (b * (S.L : ℝ) ^ 2) * (γ.length / (S.L : ℝ) ^ j) := by ring
      _ ≤ 6 * (b * (S.L : ℝ) ^ 2) * 1 := mul_le_mul_of_nonneg_left hlen' (by positivity)
      _ ≤ 1 / 2 := by linarith only [hb]
  have h := WalkFamilies.norm_Ad_hol_move_sub_le G₀ RelativeAverage.oneC B (by positivity) hε γ
    (fun t _ ↦ by rw [GridMaps.oneC_val]; exact one_mem _) hbond hd Z
  rw [← cfgX_eq_moveC_oneC, RelativeAverage.hol_oneC, Ad_one] at h
  exact h.trans_eq (by ring)

/-- Change of the transports in the Hölder numbers between two regular exponential fields, for a
family of matrix-valued functions (Core `lem:holder-transports`). The first site of each pair has
layer at least `j - 1`. -/
theorem holderNormOn_cfgX_le_add {ι : Type*} [Finite ι] (hB : RegField S B b)
    (hB' : RegField S B' b) (hb : 32 * (S.L : ℝ) ^ 2 * b ≤ 1)
    (hRM : S.L ^ 2 ≤ S.R * S.L ^ S.mM) {j : ℕ} {β M : ℝ} (hβ : β ≤ 1) (hM : 0 ≤ M)
    {g : ι → Fine[S] → Mat} {P : ι → Fine[S] → Fine[S] → Prop}
    (hP : ∀ i x z, P i x z → j ≤ S.toDomSeq.sc x + 1 ∧ ‖g i z‖ ≤ M) :
    holderNormOn S.L j (cfgX B) β g P ≤ holderNormOn S.L j (cfgX B') β g P + M := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  refine (holderNormOn_le_iff (add_nonneg holderNormOn_nonneg hM)).2 fun i x z γ hp hne hd hγ ↦ ?_
  obtain ⟨hx, hz⟩ := hP i x z hp
  have h' := (holderNormOn_le_iff holderNormOn_nonneg).1
    (le_refl (holderNormOn S.L j (cfgX B') β g P)) i x z γ hp hne hd hγ
  have hlen := hγ.2.2.trans_le hd
  have h₁ := norm_Ad_hol_cfgX_sub_le hB hb hRM hx hγ.1 hlen (g i z)
  have h₂ := norm_Ad_hol_cfgX_sub_le hB' hb hRM hx hγ.1 hlen (g i z)
  rw [hγ.2.2] at h₁ h₂
  set t := (Blocks.d1 x z : ℝ) / (S.L : ℝ) ^ j
  have ht : 0 < t := div_pos (by exact_mod_cast d1_pos hne) (pow_pos hL _)
  have ht₁ : t ≤ 1 := (div_le_one (pow_pos hL _)).2 (by exact_mod_cast hd)
  have htβ : t ^ (-β) * t ≤ 1 := by
    rw [← Real.rpow_add_one ht.ne']
    exact Real.rpow_le_one ht.le ht₁ (by linarith only [hβ])
  have hb₀ := mul_nonneg (sq_nonneg (S.L : ℝ)) (nonneg_of_regField hB)
  have hsub : ‖Ad ((cfgX B).hol γ) (g i z) - Ad ((cfgX B').hol γ) (g i z)‖ ≤ t * M := by
    calc
      _ ≤ ‖Ad ((cfgX B).hol γ) (g i z) - g i z‖ + ‖Ad ((cfgX B').hol γ) (g i z) - g i z‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ (g i z) _).trans_eq (by rw [norm_sub_rev (g i z)])
      _ ≤ (24 * (S.L : ℝ) ^ 2 * b) * (t * ‖g i z‖) := by linarith only [h₁, h₂]
      _ ≤ 1 * (t * M) := mul_le_mul (by linarith only [hb, hb₀])
        (mul_le_mul_of_nonneg_left hz ht.le) (by positivity) zero_le_one
      _ = t * M := one_mul _
  calc
    _ ≤ t ^ (-β) * (‖Ad ((cfgX B').hol γ) (g i z) - g i x‖ + t * M) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (Ad ((cfgX B').hol γ) (g i z)) _).trans ?_
      linarith only [hsub]
    _ = t ^ (-β) * ‖Ad ((cfgX B').hol γ) (g i z) - g i x‖ + t ^ (-β) * t * M := by ring
    _ ≤ _ := add_le_add h' (mul_le_of_le_one_left hM htβ)

end Regular

/-! ### The shell norm at the truncated field -/

section Shell

variable {S : SeqDom} {D : Set Fine[S]} {V W : Config N (SequenceAverages.N0 S)}
  {u : Form0 N (SequenceAverages.N0 S)}

/-- The layers of the blocks in [WL] `eq:shell-norm` are at most one below that of the centre
(Core `lem:distance`(ii)). -/
theorem sc_le_succ_of_mem_shellSites (hRM : 8 * S.L < S.R * S.L ^ S.mM) {v x : Fine[S]}
    (hx : x ∈ shellSites S v) : S.toDomSeq.sc v ≤ S.toDomSeq.sc x + 1 := by
  obtain ⟨y, hy, hd, hxy⟩ := hx
  have hs : S.toDomSeq.sc x = S.toDomSeq.sc y := (SmallFieldDecay.sc_mem_blk _ hy hxy).1
  rw [hs]
  refine WalkFamilies.sc_le_succ_of_dF (((S.dF_comm y v).trans_le hd).trans_lt ?_)
  exact_mod_cast hRM

/-- On the sites of a shell, the Hölder number with the transports of a regular field `e^{iB}`
exceeds the one with the transports of its truncation to a wide Dirichlet domain by at most the
supremum, for a finite family of matrix-valued functions (Core `lem:holder-transports`). -/
theorem holderNormOn_shellSites_cfgX_le_truncD_add {ι : Type*} [Finite ι]
    {B : Form1 N (SequenceAverages.N0 S)} {b β M : ℝ} (hD : WideDom S D) (hB : RegField S B b)
    (hb : 32 * (S.L : ℝ) ^ 2 * b ≤ 1) (hm : 1 ≤ S.mM) (hR : 9 * S.L ≤ S.R) (hβ : β ≤ 1)
    (hM : 0 ≤ M) {g : ι → Fine[S] → Mat} {v : Fine[S]}
    (hg : ∀ i, ∀ x ∈ shellSites S v, ‖g i x‖ ≤ M) :
    holderNormOn S.L (S.toDomSeq.sc v) (cfgX B) β g
        (fun _ x z ↦ x ∈ shellSites S v ∧ z ∈ shellSites S v) ≤
      holderNormOn S.L (S.toDomSeq.sc v) (cfgX (truncD S D B)) β g
        (fun _ x z ↦ x ∈ shellSites S v ∧ z ∈ shellSites S v) + M := by
  have hL := S.Lpos
  have hRM : S.L ^ 2 ≤ S.R * S.L ^ S.mM := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (Nat.le_self_pow (by omega) _)
  have hRM' : 8 * S.L < S.R * S.L ^ S.mM :=
    (by omega : 8 * S.L < S.R).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have hB' : RegField S (truncD S D B) b := regField_truncD (fun x hx ↦ (hD.hwide x hx).1)
    ⟨fun i x μ _ ↦ hB.hA i x μ, fun i x μ ν _ _ ↦ hB.hdA i x μ ν⟩ (nonneg_of_regField hB)
  exact holderNormOn_cfgX_le_add hB hB' hb hRM hβ hM fun i x z hp ↦
    ⟨sc_le_succ_of_mem_shellSites hRM' hp.1, hg i z hp.2⟩

/-- The shell norm with the transports of a regular field `e^{iB}` is at most twice the one with the
transports of its truncation to a wide Dirichlet domain, for a function supported in the domain
([WL] `eq:shell-norm`, Core `lem:holder-transports`). -/
theorem shellNorm_cfgX_le_mul_truncD {B : Form1 N (SequenceAverages.N0 S)} {b β : ℝ}
    (hD : WideDom S D) (hB : RegField S B b) (hb : 32 * (S.L : ℝ) ^ 2 * b ≤ 1)
    (hm : 1 ≤ S.mM) (hR : 9 * S.L ≤ S.R) (hβ : β ≤ 1) (hu : ∀ x ∉ D, u x = 0) (v : Fine[S]) :
    shellNorm S (cfgX B) β u (S.toDomSeq.sc v) (shellSites S v) ≤
      2 * shellNorm S (cfgX (truncD S D B)) β u (S.toDomSeq.sc v) (shellSites S v) := by
  have hg : D0 (aC S) (cfgX B) u = D0 (aC S) (cfgX (truncD S D B)) u :=
    D0_eq_of_eqOn_nearD _ (fun μ x hx ↦ (cfgX_agree (truncD_of_mem hx)).symm) hu
  have h := holderNormOn_shellSites_cfgX_le_truncD_add hD hB hb hm hR hβ
    (shellNorm_nonneg S (cfgX (truncD S D B)) β u (S.toDomSeq.sc v) (X := shellSites S v))
    fun μ x hx ↦ SequenceOperators.norm_D0_le_shellNorm _ _ _ _ _ hx μ
  rw [two_mul, shellNorm, hg]
  exact (add_le_add_right h _).trans_eq (add_assoc _ _ _).symm

/-! ### Locality of the shell norm -/

/-- A Hölder number at the scale of a layer reads the configuration on the bonds of `layerNbhd`, if
the functions vanish at the sites which are not next to the Dirichlet domain
(Core `eq:holder`, `lem:cube-small-field`(iii)). -/
theorem holderNormOn_eq_of_eqOn_layerNbhd {ι : Type*}
    (he : ∀ μ x, x ∈ layerNbhd S D → x + unit _ μ ∈ layerNbhd S D → V μ x = W μ x)
    {g : ι → Fine[S] → Mat} (hg : ∀ i, ∀ x ∉ nearD S D, g i x = 0) (β : ℝ) (v : Fine[S])
    (P : ι → Fine[S] → Fine[S] → Prop) :
    holderNormOn S.L (S.toDomSeq.sc v) V β g P = holderNormOn S.L (S.toDomSeq.sc v) W β g P := by
  classical
  have hnear {p q : Fine[S]} (hq : q ∈ nearD S D)
      (hpq : Blocks.d1 p q ≤ S.L ^ S.toDomSeq.sc v) : p ∈ layerNbhd S D := by
    refine mem_layerNbhd_iff.2 ⟨q, hq, v, RetainedVariational.dist_ef_le_mul_sp_iff.2 ?_⟩
    have h : (Blocks.dinf p q : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc v := by
      exact_mod_cast (Blocks.dinf_le_d1 p q).trans hpq
    exact h.trans (le_mul_of_one_le_left (by positivity) one_le_two)
  -- A pair contributes only if one of its sites is next to the domain.
  have key (i x z) {γ : List (Bond (SequenceAverages.N0 S))}
      (hd : Blocks.d1 x z ≤ S.L ^ S.toDomSeq.sc v) (hγ : IsShortest x z γ) :
      Ad (V.hol γ) (g i z) - g i x = Ad (W.hol γ) (g i z) - g i x := by
    by_cases hz : z ∈ nearD S D
    · have hmem (p) (hp : Blocks.d1 x p + Blocks.d1 p z = Blocks.d1 x z) : p ∈ layerNbhd S D :=
        hnear hz (by omega)
      have hE : EqOnBondsIn (Finset.univ.filter (· ∈ layerNbhd S D)) V W := fun b hb ↦
        he b.1 b.2 (Finset.mem_filter.1 (mem_bondsIn.1 hb).1).2
          (Finset.mem_filter.1 (mem_bondsIn.1 hb).2).2
      rw [Config.hol_congr hE fun t ht ↦ ?_]
      obtain ⟨h₁, h₂⟩ := between_of_shortest hγ t ht
      simp [hmem _ h₁, hmem _ h₂]
    · simp [hg i z hz, Ad]
  refine congrArg sSup (Set.ext fun t ↦ exists₄_congr fun i x z γ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun hd ↦ and_congr_right fun hγ ↦ ?_)
  rw [key i x z hd hγ]

/-- [WL] `eq:shell-norm` of a function supported in a Dirichlet domain reads the configuration on
the bonds of `layerNbhd` (Core `lem:cube-small-field`(iii)). -/
theorem shellNorm_eq_of_eqOn_layerNbhd
    (he : ∀ μ x, x ∈ layerNbhd S D → x + unit _ μ ∈ layerNbhd S D → V μ x = W μ x)
    (hu : ∀ x ∉ D, u x = 0) (β : ℝ) (v : Fine[S]) (X : Set Fine[S]) :
    shellNorm S V β u (S.toDomSeq.sc v) X = shellNorm S W β u (S.toDomSeq.sc v) X := by
  have hg : D0 (aC S) V u = D0 (aC S) W u := D0_eq_of_eqOn_nearD _
    (fun μ x hx ↦ he μ x (nearD_subset_layerNbhd hx) (add_unit_mem_layerNbhd hx μ)) hu
  rw [shellNorm, shellNorm, hg, holderNormOn_eq_of_eqOn_layerNbhd he
    (fun μ x hx ↦ D0_eq_zero_of_notMem_nearD _ hu μ hx)]

end Shell

/-! ### Unitary configurations near the domain -/

/-- The configuration is unitary on the bonds with both ends in `E`. On the whole lattice this is
`Config.IsGaugeField` (Core `def:configurations`). -/
def IsUnitaryOn {n : ℕ} (V : Config N n) (E : Set (Site n)) : Prop :=
  ∀ μ x, x ∈ E → x + unit n μ ∈ E → (V μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ

theorem isUnitaryOn_iff {n : ℕ} {V : Config N n} {E : Set (Site n)} :
    IsUnitaryOn V E ↔
      ∀ μ x, x ∈ E → x + unit n μ ∈ E → (V μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  Iff.rfl

/-- A unitary gauge transformation preserves `IsUnitaryOn` (Core `eq:gauge-transformation`). -/
theorem isUnitaryOn_gauge_iff {n : ℕ} {V : Config N n} {E : Set (Site n)}
    {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    IsUnitaryOn (V.gauge u) E ↔ IsUnitaryOn V E := by
  refine forall₂_congr fun μ x ↦ forall₂_congr fun _ _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := mul_mem (mul_mem (SupportCont.unitary_inv (hu x)) h) (hu (x + unit _ μ))
    simpa [Config.gauge, mul_assoc] using h'
  · simpa [Config.gauge] using
      mul_mem (mul_mem (hu x) h) (SupportCont.unitary_inv (hu (x + unit _ μ)))

/-- A field that is small near a Dirichlet domain is unitary on the bonds of `layerNbhd`, since its
complex part has the bound zero (Supplement `def:two-local-sequences`(iii)). -/
theorem IsSmallNear.isUnitaryOn_layerNbhd {S : SeqDom} {G : GaugeGroup N}
    {V : Config N (SequenceAverages.N0 S)} {Ω : Set (Tor (ellT S.L S.mT))} {α : ℝ}
    (h : IsSmallNear S G V Ω α) : IsUnitaryOn V (layerNbhd S (S.ef ⁻¹' Ω)) := by
  obtain ⟨j, Q, hs, hj, hQ⟩ := h.small
  have hE := layerNbhd_subset_of_dist_le hj hQ
  exact fun μ x hx hx' ↦ G.unitary _ (hs.mem_carrier (hE hx) (hE hx'))

/-! ### The scalar propagator -/

section Propagator

variable [NeZero N] {G : GaugeGroup N}

/-- The estimate of [WL] `eq:shell-norm` for the scalar propagator of one run, for a configuration
which is unitary near the Dirichlet domain. -/
private def HasShellBound (β r C : ℝ) : RunEstimate N := fun S _ hG V D ↦
  IsUnitaryOn V (layerNbhd S D) →
  ∀ w ∈ detB S.toDomSeq, ∀ f : Form0 N (SequenceAverages.N0 S),
    Function.support f ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc w) w) → ∀ v ∈ detB S.toDomSeq,
    shellNorm S V β (Gp S hG (fun _ ↦ True) logM V 1 D f) (S.toDomSeq.sc v) (shellSites S v) ≤
      C * ‖f‖ * sp S.L S.k (S.toDomSeq.sc v) * Real.exp (-(r * S.dF v w))

/-- The estimate of [WL] `eq:shell-norm` satisfies the conditions of the transfer in the proof of
Supplement `prop:data-operators`. -/
private theorem isLocalCovariant_hasShellBound (β r : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    IsLocalCovariant (HasShellBound (N := N) β r C) where
  of_reblock h hV w hw f hf v hv := by
    have h' := h (by rwa [layerNbhd_retainedBaseReblock]) w hw f hf v hv
    simp only [toDomSeq_retainedBaseReblock, dF_retainedBaseReblock] at h'
    exact h'
  congr_lieC {S G G' hG hG' V D} e h := by
    unfold HasShellBound at h ⊢
    rwa [Gp_congr S hG hG' e] at h
  gauge {S G hG V D u} hu hy _ h hV w hw f hf v hv := by
    have hv' (x) := G.carrier.inv_mem (hu x)
    have huU (x) := G.unitary _ (hu x)
    let f' := AdF0 (fun x ↦ (u x)⁻¹) f
    have hn : ‖f'‖ ≤ ‖f‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      (norm_AdF0_le hv' (norm_le_pi_norm f))
    have hgp : Gp S hG (fun _ ↦ True) logM (V.gauge u) 1 D f =
        AdF0 u (Gp S hG (fun _ ↦ True) logM V 1 D f') :=
      (congrArg _ (AdF0_inv u f).symm).trans
        (SFCov.Gp_gauge_loc_of_mem_carrier S hG V u hy hu 1 D f')
    rw [hgp, shellNorm_gauge _ _ _ _ _ _ u huU]
    have h₀ := Lattices.sp_pos (k := S.k) S.Lpos (S.toDomSeq.sc v)
    exact (h ((isUnitaryOn_gauge_iff huU).1 hV) w hw f' ((support_AdF0_subset _ f).trans hf)
      v hv).trans (by gcongr)
  of_agree {S G hG V W D} he hq' _ h hV w hw f hf v hv := by
    have hg := Gp_local hG (fun μ x hx ↦ he μ x (nearD_subset_layerNbhd hx)
      (add_unit_mem_layerNbhd hx μ)) hq' 1
    rw [hg, shellNorm_eq_of_eqOn_layerNbhd he (fun x hx ↦ GridMaps.Gp_supp S hG _ _ W 1 D f hx)]
    exact h (fun μ x hx hx' ↦ he μ x hx hx' ▸ hV μ x hx hx') w hw f hf v hv

omit [NeZero N] in
/-- The truncation of `e^{iB}` is unitary on the torus if `e^{iB}` is unitary near the domain. -/
theorem isGaugeField_cfgX_truncD {S : SeqDom} {D : Set Fine[S]}
    {B : Form1 N (SequenceAverages.N0 S)} (hU : IsUnitaryOn (cfgX B) (layerNbhd S D)) :
    (cfgX (truncD S D B)).IsGaugeField := by
  intro μ x
  by_cases hx : x ∈ nearD S D
  · rw [cfgX_agree (truncD_of_mem (X := B) (μ := μ) hx)]
    exact hU μ x (nearD_subset_layerNbhd hx) (add_unit_mem_layerNbhd hx μ)
  · rw [cfgX_agree (X' := 0) (truncD_of_not_mem hx), cfgX_zero]
    exact (Matrix.unitaryGroup (Fin N) ℂ).one_mem

/-- **The shell norm of the scalar propagator of one run**, [WL] `eq:shell-norm` with Core
`thm:propagators`(iv), (v), for every field which is small near a wide Dirichlet domain
(Supplement `def:two-local-sequences`(iii)), as used in `prop:data-operators`(i). The thresholds and
the rate do not depend on the Hölder exponent. No connectedness of the group is required. -/
theorem exists_shellNorm_Gp_le [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ)
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ : ℕ) (α r : ℝ), 0 < α ∧ 0 < r ∧ ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ S : SeqDom, S.L = L → m₀ ≤ S.mM → ∀ Ω V, IsSmallNear S G V Ω α →
      ∀ w ∈ detB S.toDomSeq, ∀ f : Form0 N (SequenceAverages.N0 S),
        Function.support f ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc w) w) → ∀ v ∈ detB S.toDomSeq,
        shellNorm S V β (Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' Ω) f) (S.toDomSeq.sc v)
            (shellSites S v) ≤
          C * ‖f‖ * sp S.L S.k (S.toDomSeq.sc v) * Real.exp (-(r * S.dF v w)) := by
  have h₀ := G.lieInput_identityComponent_iff.mpr hG
  obtain ⟨m, hm, a, r, ha, hr, H⟩ := exists_shellNorm_Gp_le_of_regular h₀ L hodd (by omega)
  have hL₀ : (0 : ℝ) < L := by positivity
  let b := min a (1 / (32 * (L : ℝ) ^ 2))
  have hb : 0 < b := by unfold b; positivity
  have hbL : 32 * (L : ℝ) ^ 2 * b ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨m₀, α, hα, transfer⟩ := exists_forall_isLocalCovariant_of_isSmallNear hG L hL m hb
  refine ⟨m₀, α, r, hα, hr, fun β hβ ↦ ?_⟩
  obtain ⟨C, hC, hc⟩ := H β hβ
  refine ⟨2 * C, by positivity, fun S hSL hmS Ω V hV ↦
    transfer _ (isLocalCovariant_hasShellBound β r (by positivity)) ?_ S hSL hmS Ω V hV
      hV.isUnitaryOn_layerNbhd⟩
  intro _ S hSL hmS hR Ω hW B hB hreg hU w hw f hf v hv
  obtain ⟨hq, -⟩ := averages_cfgX_truncD (hm.trans hmS) (by omega) hW B
  have hg := Gp_local h₀ (ΩD := S.ef ⁻¹' Ω)
    (fun μ x hx ↦ (cfgX_agree (truncD_of_mem (X := B) (μ := μ) hx)).symm) hq 1
  have h := hc S hSL hmS hR Ω hW B b hb.le (min_le_left _ _) (fun μ x _ ↦ hB μ x)
    (hreg.regCovFieldOn_oneC _) _ rfl (isGaugeField_cfgX_truncD hU) w hw f hf v hv
  rw [hg]
  refine (shellNorm_cfgX_le_mul_truncD hW hreg (by rwa [hSL]) (by omega) (by omega) hβ.2.le
    (fun x hx ↦ GridMaps.Gp_supp S h₀ _ _ _ 1 _ f hx) v).trans ?_
  exact (mul_le_mul_of_nonneg_left h two_pos.le).trans_eq (by ring)

end Propagator

end CoreLean.WilsonLoop
