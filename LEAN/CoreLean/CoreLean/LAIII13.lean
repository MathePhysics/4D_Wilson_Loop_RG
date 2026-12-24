module

public import CoreLean.LAIII2
public import CoreLean.PolarisationSum
public import CoreLean.LAIII12

@[expose] public section

/-! # `prop:localised-action`(iii): the arithmetic of the sums over the constituents of the first kind

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds": "Since
`κ₁ − 1 ⩾ 15κ + 1` and `⅘ · 18 ⩽ 15`, `eq:constituent-direct` and `eq:constituent-expansion` give
`|f_{𝔠,Y}| ⩽ (C/𝗆)E₀η₀e^{−⅘κd_n(Y)}ω_M^{max{0,n−i_X−1}}e^{−κd_j(X)/5}e^{−#(Y∖X̂)}`. […] `#(X) ⩽ 2⁹e^{d_j(X)}` […]
`#(X̂) ⩽ 2⁹(1 + d_j(X))`, so that `e^{−2⁹d_j(X)}e^{−#(Y∖X̂)} ⩽ e^{2⁹}e^{−#(Y)}`. Since `κ ⩾ 2^{15}`, we have
`κ/5 − 2 ⩾ κ/10 + κ/20 + 2⁹`", and "With `p ≔ i − j` and `m ≔ n − i` the double sum is at most the product".

* `exp_algebra_triple`: with `D ⩽ d + 18R`, `c ⩽ 2⁸(2 + d)`, `ĉ ⩽ c`, `#Y = ĉ + R`, `κ_p − 1 ⩾ 15κ + 1`,
  `κ/20 ⩾ 2 + 2⁸`: `c²e^{−κd}e^{−(κ_p−1)R} ⩽ 2^{18}e^{2⁹}e^{−⅘κD}e^{−#Y}e^{−κd/10}e^{−κd/20}`.
* `double_sum_le`: `Σ_{j ⩽ n}Σ_{j ⩽ i ⩽ n}a_{n−i}b_{i−j} ⩽ (Σ_{m ⩽ n}a_m)(Σ_{p ⩽ n}b_p)` for `a, b ⩾ 0`.
* `card_mul_exp_neg_le`: `x e^{−x} ⩽ 1`. -/

open Set Finset
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedUnit

/-- **The exponents of a constituent of the first kind** (see the module documentation). -/
theorem exp_algebra_triple {κ κp d D R c ch Yc : ℝ} (hκ : 0 ≤ κ) (hκp : 15 * κ + 1 ≤ κp - 1)
    (hκ20 : 2 + 2 ^ 8 ≤ κ / 20) (hd : 0 ≤ d) (hR : 0 ≤ R) (hDd : D ≤ d + 18 * R) (hc0 : 0 ≤ c)
    (hc : c ≤ 2 ^ 8 * (2 + d)) (hch : ch ≤ c) (hY : Yc = ch + R) :
    c ^ 2 * Real.exp (-(κ * d)) * Real.exp (-((κp - 1) * R)) ≤
      2 ^ 18 * Real.exp (2 ^ 9) * Real.exp (-(4 / 5 * κ * D)) * Real.exp (-Yc) *
        Real.exp (-(κ / 10 * d)) * Real.exp (-(κ / 20 * d)) := by
  -- `c² ⩽ 2^{16}(2 + d)² ⩽ 2^{18}e^{2d}`
  have h2d : 2 + d ≤ 2 * Real.exp d := by have := Real.add_one_le_exp d; linarith
  have hc2 : c ^ 2 ≤ 2 ^ 18 * Real.exp (2 * d) := by
    have h1 : c ^ 2 ≤ (2 ^ 8 * (2 + d)) ^ 2 := pow_le_pow_left₀ hc0 hc 2
    have h2 : (2 ^ 8 * (2 + d)) ^ 2 ≤ (2 ^ 8 * (2 * Real.exp d)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h2d (by norm_num)) 2
    have h3 : (2 ^ 8 * (2 * Real.exp d)) ^ 2 = 2 ^ 18 * Real.exp (2 * d) := by
      rw [show (2 : ℝ) * d = d + d by ring, Real.exp_add]; ring
    linarith
  -- the exponent
  have hexp : 2 * d + (-(κ * d)) + (-((κp - 1) * R)) ≤
      2 ^ 9 + (-(4 / 5 * κ * D)) + (-Yc) + (-(κ / 10 * d)) + (-(κ / 20 * d)) := by
    have h1 : (15 * κ + 1) * R ≤ (κp - 1) * R := mul_le_mul_of_nonneg_right hκp hR
    have h2 : 4 / 5 * κ * D ≤ 4 / 5 * κ * (d + 18 * R) := mul_le_mul_of_nonneg_left hDd (by positivity)
    have h3 : (2 + 2 ^ 8) * d ≤ κ / 20 * d := mul_le_mul_of_nonneg_right hκ20 hd
    have h4 : 0 ≤ κ * R := mul_nonneg hκ hR
    linarith
  have hE : Real.exp (2 * d) * Real.exp (-(κ * d)) * Real.exp (-((κp - 1) * R)) ≤
      Real.exp (2 ^ 9) * Real.exp (-(4 / 5 * κ * D)) * Real.exp (-Yc) * Real.exp (-(κ / 10 * d)) *
        Real.exp (-(κ / 20 * d)) := by
    simp only [← Real.exp_add]
    exact Real.exp_le_exp.2 hexp
  calc c ^ 2 * Real.exp (-(κ * d)) * Real.exp (-((κp - 1) * R))
      ≤ 2 ^ 18 * Real.exp (2 * d) * Real.exp (-(κ * d)) * Real.exp (-((κp - 1) * R)) := by
        gcongr
    _ = 2 ^ 18 * (Real.exp (2 * d) * Real.exp (-(κ * d)) * Real.exp (-((κp - 1) * R))) := by ring
    _ ≤ 2 ^ 18 * (Real.exp (2 ^ 9) * Real.exp (-(4 / 5 * κ * D)) * Real.exp (-Yc) * Real.exp (-(κ / 10 * d)) *
        Real.exp (-(κ / 20 * d))) := mul_le_mul_of_nonneg_left hE (by norm_num)
    _ = _ := by ring

/-- **The double sum is at most the product of the sums** (see the module documentation). -/
theorem double_sum_le (n : ℕ) {a b : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (hb : ∀ p, 0 ≤ b p) :
    ∑ j ∈ range (n + 1), ∑ i ∈ (range (n + 1)).filter (fun i => j ≤ i), a (n - i) * b (i - j) ≤
      (∑ m ∈ range (n + 1), a m) * ∑ p ∈ range (n + 1), b p := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_sigma']
  refine Finset.sum_le_sum_of_injOn (fun x => (n - x.2, x.2 - x.1)) ?_ ?_
    (fun x _ => le_rfl) (fun x _ _ => mul_nonneg (ha _) (hb _))
  · rintro ⟨j, i⟩ hji ⟨j', i'⟩ hji' e
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hji hji'
    simp only [Prod.mk.injEq] at e
    have h1 : i = i' := by omega
    have h2 : j = j' := by omega
    subst h1; subst h2; rfl
  · intro y hy
    obtain ⟨⟨j, i⟩, hji, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hj, hi⟩ := Finset.mem_sigma.1 hji
    obtain ⟨hi, hji'⟩ := Finset.mem_filter.1 hi
    have hj' := Finset.mem_range.1 hj
    have hi' := Finset.mem_range.1 hi
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩

/-- `x e^{−x} ⩽ 1`. -/
theorem mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h := Real.add_one_le_exp x
  have hpos := Real.exp_pos x
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hpos]
  linarith

open Lattices DomainGrid SeqDom SequenceAverages WalkFamilies

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- The constant of `eq:domain-sum`. -/
abbrev Cdom : ℝ := 2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)

/-- **`eq:domain-sum` over the domains in `Y`, split by an index** (see the module documentation): for domains `X ∈ 𝐃_j`
in `Y`, not empty, with an index `ι(X) ⩽ n` and weights `g(ι(X)) ⩾ 0`,
`Σ_X g(ι(X))e^{−κ'd_j(X)} ⩽ #(Y)(L^{n−j} + 1)⁴C_dom Σ_{i ⩽ n}g(i)`: each domain contains the centre of one of its
cubes, a cube of `π_j` in `Y` (`card_cubes_centreYc_le`), and `domain_sum_point` bounds the sum over the domains
containing a point. -/
theorem sum_domains_split_le {j : ℕ} (hjn : j ≤ n) (hnk : n ≤ S.k) {κ' : ℝ}
    (hκ' : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ') (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (DX : Finset (Set (Tor (ellT S.L S.mT))))
    (hDX : ∀ X ∈ DX, RetainedSmallField.IsLocDomain S j X ∧ X.Nonempty ∧ X ⊆ centreYc S n mw hmw' hC Y)
    (ι : Set (Tor (ellT S.L S.mT)) → ℕ) (hι : ∀ X ∈ DX, ι X ≤ n) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ X ∈ DX, g (ι X) * Real.exp (-κ' * RetainedSmallField.linearSize S j X) ≤
      (Y.card * (S.L ^ (n - j) + 1) ^ 4 : ℕ) * Cdom * ∑ i ∈ range (n + 1), g i := by
  have hjk : j ≤ S.k := le_trans hjn hnk
  set Kc := cubesIn (RetainedSmallField.scale_period S hjk) (centreYc S n mw hmw' hC Y) with hKc
  -- the domains in `Y` contain the centres of cubes of `π_j` in `Y`
  have hcover : DX ⊆ Kc.biUnion fun k => RetainedSmallField.polDomains S hjk
      (castP (RetainedSmallField.scale_period S hjk) (centre _ _ k)) := by
    intro X hX
    obtain ⟨hXd, hne, hXY⟩ := hDX X hX
    obtain ⟨Cs, hCs, hXC, hch⟩ := hXd
    have hsub : X ⊆ castP (RetainedSmallField.scale_period S hjk) '' cubes _ _
        (cubesIn (RetainedSmallField.scale_period S hjk) X) := by
      rw [hXC]; exact union_sub_castP_cubes (RetainedSmallField.scale_period S hjk) hCs
    obtain ⟨y, hy⟩ := hne
    obtain ⟨w, hw, -⟩ := hsub hy
    obtain ⟨k, hk, -⟩ := mem_iUnion₂.1 hw
    have hkX := (mem_cubesIn_castP _ X k).1 hk
    have hs : 0 < RetainedSmallField.gridSide S (S.L ^ S.mM) j := RetainedSmallField.gridSide_pos S S.mM j
    have hcen : castP (RetainedSmallField.scale_period S hjk) (centre _ _ k) ∈ X :=
      hkX (mem_image_of_mem _ (Metric.mem_closedBall_self (by linarith)))
    refine Finset.mem_biUnion.2 ⟨k, (mem_cubesIn_castP _ _ k).2 (hkX.trans hXY), ?_⟩
    exact (RetainedSmallField.mem_polDomains S hjk _ X).2 ⟨⟨Cs, hCs, hXC, hch⟩, hcen⟩
  -- the sum over the domains is at most `#cubes · C_dom`
  have hdom : ∑ X ∈ DX, Real.exp (-κ' * RetainedSmallField.linearSize S j X) ≤ (Kc.card : ℝ) * Cdom := by
    calc ∑ X ∈ DX, Real.exp (-κ' * RetainedSmallField.linearSize S j X)
        ≤ ∑ X ∈ Kc.biUnion (fun k => RetainedSmallField.polDomains S hjk
            (castP (RetainedSmallField.scale_period S hjk) (centre _ _ k))),
            Real.exp (-κ' * RetainedSmallField.linearSize S j X) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => (Real.exp_pos _).le
      _ ≤ ∑ k ∈ Kc, ∑ X ∈ RetainedSmallField.polDomains S hjk
            (castP (RetainedSmallField.scale_period S hjk) (centre _ _ k)),
            Real.exp (-κ' * RetainedSmallField.linearSize S j X) :=
          Contracted.Grid.sum_biUnion_le' _ _ fun _ => (Real.exp_pos _).le
      _ ≤ ∑ _k ∈ Kc, Cdom := Finset.sum_le_sum fun k _ => RetainedSmallField.domain_sum_point S hjk hκ' _
      _ = (Kc.card : ℝ) * Cdom := by rw [Finset.sum_const, nsmul_eq_mul]
  have hKcard : (Kc.card : ℝ) ≤ (Y.card * (S.L ^ (n - j) + 1) ^ 4 : ℕ) := by
    exact_mod_cast card_cubes_centreYc_le S n mw hmw' hC hjn hnk Y
  -- the split by the index
  have hsplit : ∑ X ∈ DX, g (ι X) * Real.exp (-κ' * RetainedSmallField.linearSize S j X) =
      ∑ i ∈ range (n + 1), ∑ X ∈ DX.filter (fun X => ι X = i),
        g (ι X) * Real.exp (-κ' * RetainedSmallField.linearSize S j X) :=
    (Finset.sum_fiberwise_of_maps_to (fun X hX => Finset.mem_range.2 (Nat.lt_succ_of_le (hι X hX))) _).symm
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ∑ X ∈ DX.filter (fun X => ι X = i), g (ι X) * Real.exp (-κ' * RetainedSmallField.linearSize S j X) =
      g i * ∑ X ∈ DX.filter (fun X => ι X = i), Real.exp (-κ' * RetainedSmallField.linearSize S j X) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun X hX => by rw [(Finset.mem_filter.1 hX).2]
  have h2 : ∑ X ∈ DX.filter (fun X => ι X = i), Real.exp (-κ' * RetainedSmallField.linearSize S j X) ≤
      (Kc.card : ℝ) * Cdom :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le).trans hdom
  rw [h1]
  have hCdom : (0 : ℝ) ≤ Cdom := by unfold Cdom; positivity
  calc g i * ∑ X ∈ DX.filter (fun X => ι X = i), Real.exp (-κ' * RetainedSmallField.linearSize S j X)
      ≤ g i * ((Kc.card : ℝ) * Cdom) := mul_le_mul_of_nonneg_left h2 (hg i)
    _ ≤ g i * ((Y.card * (S.L ^ (n - j) + 1) ^ 4 : ℕ) * Cdom) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKcard hCdom) (hg i)
    _ = _ := by ring

end RetainedUnit
end CoreLean
