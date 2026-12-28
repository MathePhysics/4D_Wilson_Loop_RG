module

public import CoreLean.RetainedHaarDensity
public import CoreLean.ActionSymbolZero
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # The kernel of the minimal form on a torus

The kernel of the polarisation of the action, in the normalisation of the core (coefficients with respect to the
normalised trace), is `kerK(x) = K⁻⁴Σ_{q ≠ 0}Re χ_q(−x)Π^♯_{μν}(q)` on the torus of the side `K` (`kernel_formula`).
Its transform is `½(Π^♯(−q) + \overline{Π^♯(q)})` at `q ≠ 0` and `0` at `q = 0` (`hat_kerK`), by the orthogonality of
the characters. Under the reduction of the torus of the side `nK` to that of the side `K`, the momentum `nq` of the
larger torus has the centred representative `n` times that of `q` (`rep_emb`, `pk_emb`), and the characters
correspond (`ch_red_emb`); so the transform of the periodisation of a function at `q` is its transform at `nq`
(`hat_fibre`), and the kernel of the side `K` is the periodisation of that of the side `nK` (`kerK_periodic`).
* `kerK`, `hat_kerK`, `rep_emb`, `pk_emb`, `ch_red_emb`, `hat_fibre`, `kerK_periodic`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open TorusFourier MomentumSymbols

/-- The kernel `K⁻⁴Σ_{q ≠ 0}Re χ_q(−x)Π^♯_{μν}(q)`. -/
def kerK (r K : ℕ) [NeZero K] (μ ν : Fin 4) (x : TorusFourier.Tor K) : ℝ :=
  ((K : ℝ) ^ 4)⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : TorusFourier.Tor K => q ≠ 0),
    (ch q (-x) * actSym r μ ν (MomentumTorus.pk K q)).re

/-- **The transform of the kernel.** -/
lemma hat_kerK (r K : ℕ) [NeZero K] (μ ν : Fin 4) (s : TorusFourier.Tor K) :
    hat (fun x => (kerK r K μ ν x : ℂ)) s = if s = 0 then 0 else
      (1 / 2 : ℂ) * (actSym r μ ν (MomentumTorus.pk K (-s)) + starRingEnd ℂ (actSym r μ ν (MomentumTorus.pk K s))) := by
  classical
  have hK : ((K : ℂ) ^ 4) ≠ 0 := N4_ne
  -- the real part as half the sum with the conjugate
  have hre : ∀ x q, (((ch q (-x) * actSym r μ ν (MomentumTorus.pk K q)).re : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (ch (-q) x * actSym r μ ν (MomentumTorus.pk K q) +
        ch q x * starRingEnd ℂ (actSym r μ ν (MomentumTorus.pk K q))) := fun x q => by
    rw [Complex.re_eq_add_conj, map_mul, conj_ch, ← ch_neg_left q x, ch_neg_left q (-x), neg_neg]
    ring
  unfold hat kerK
  push_cast
  simp only [hre, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- the orthogonality of the characters
  have horth : ∀ q : TorusFourier.Tor K, ∑ z : TorusFourier.Tor K, ch (-s) z * (((K : ℂ) ^ 4)⁻¹ *
      ((1 / 2 : ℂ) * (ch (-q) z * actSym r μ ν (MomentumTorus.pk K q) +
        ch q z * starRingEnd ℂ (actSym r μ ν (MomentumTorus.pk K q))))) =
      (1 / 2 : ℂ) * ((if q = -s then actSym r μ ν (MomentumTorus.pk K q) else 0) +
        (if q = s then starRingEnd ℂ (actSym r μ ν (MomentumTorus.pk K q)) else 0)) := fun q => by
    have h1 : ∑ z : TorusFourier.Tor K, ch (-s) z * ch (-q) z = if q = -s then (K : ℂ) ^ 4 else 0 := by
      simp only [← ch_add_left]
      rw [orth]
      congr 1
      apply propext
      constructor <;> intro h
      · have h' := add_eq_zero_iff_eq_neg.1 h
        rw [neg_neg] at h'
        exact h'.symm
      · rw [h, neg_neg, neg_add_cancel]
    have h2 : ∑ z : TorusFourier.Tor K, ch (-s) z * ch q z = if q = s then (K : ℂ) ^ 4 else 0 := by
      simp only [← ch_add_left]
      rw [orth]
      congr 1
      apply propext
      rw [neg_add_eq_zero, eq_comm]
    have e : ∀ z : TorusFourier.Tor K, ch (-s) z * (((K : ℂ) ^ 4)⁻¹ *
        ((1 / 2 : ℂ) * (ch (-q) z * actSym r μ ν (MomentumTorus.pk K q) +
          ch q z * starRingEnd ℂ (actSym r μ ν (MomentumTorus.pk K q))))) =
        ((K : ℂ) ^ 4)⁻¹ * (1 / 2 : ℂ) * (ch (-s) z * ch (-q) z * actSym r μ ν (MomentumTorus.pk K q) +
          ch (-s) z * ch q z * starRingEnd ℂ (actSym r μ ν (MomentumTorus.pk K q))) := fun z => by ring
    simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, h1, h2]
    have hK1 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
    split_ifs <;> field_simp <;> ring
  simp only [horth, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_ne_zero]
  split_ifs <;> simp_all

section Periodic

variable (r K : ℕ) [NeZero K]

lemma emb_add (s t : TorusFourier.Tor K) : MomentumTorus.emb r K (s + t) = MomentumTorus.emb r K s + MomentumTorus.emb r K t := by
  funext i
  simp only [MomentumTorus.emb, Pi.add_apply, ZMod.val_add]
  have h := LevelsBridge.cast_mul_mod (2 * r + 1) K ((s i).val + (t i).val)
  rw [← Nat.cast_mul, h]
  push_cast
  ring

omit [NeZero K] in
lemma emb_zero : MomentumTorus.emb r K 0 = 0 := by
  funext i; simp [MomentumTorus.emb]

lemma emb_neg (s : TorusFourier.Tor K) : MomentumTorus.emb r K (-s) = -MomentumTorus.emb r K s := by
  have h := emb_add r K (-s) s
  rw [neg_add_cancel, emb_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma emb_injective : Function.Injective (MomentumTorus.emb r K) := by
  intro x y he
  funext i
  have h := congrFun he i
  simp only [MomentumTorus.emb] at h
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff', MomentumTorus.NN,
    Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at h
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (by omega) h)

/-- **The centred representative of `nq` is `n` times that of `q`.** -/
lemma rep_emb (s : TorusFourier.Tor K) (i : Fin 4) :
    MomentumTorus.rep (MomentumTorus.NN r K) (MomentumTorus.emb r K s) i = (2 * r + 1) * MomentumTorus.rep K s i := by
  unfold MomentumTorus.rep
  rw [ZMod.valMinAbs_spec]
  constructor
  · show ((2 * r + 1 : ℕ) : ZMod (MomentumTorus.NN r K)) * (((s i).val : ℕ) : ZMod (MomentumTorus.NN r K)) = _
    have hd : (K : ℤ) ∣ ((s i).val : ℤ) - (s i).valMinAbs := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ZMod.coe_valMinAbs, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    obtain ⟨c, hc⟩ := hd
    rw [show ((2 * r + 1 : ℕ) : ZMod (MomentumTorus.NN r K)) * (((s i).val : ℕ) : ZMod (MomentumTorus.NN r K)) =
      (((2 * r + 1 : ℕ) * ((s i).val : ℤ) : ℤ) : ZMod (MomentumTorus.NN r K)) by push_cast; ring]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨-c, ?_⟩
    unfold MomentumTorus.NN
    push_cast
    linear_combination (-(2 * (r : ℤ) + 1)) * hc
  · have h := ZMod.valMinAbs_mem_Ioc (s i)
    unfold MomentumTorus.NN
    push_cast
    obtain ⟨h1, h2⟩ := h
    have hn : (0 : ℤ) < 2 * r + 1 := by positivity
    constructor
    · nlinarith only [h1, hn]
    · nlinarith only [h2, hn]

lemma pk_emb (s : TorusFourier.Tor K) :
    MomentumTorus.pk (MomentumTorus.NN r K) (MomentumTorus.emb r K s) = MomentumTorus.pk K s := by
  funext i
  unfold MomentumTorus.pk
  rw [rep_emb]
  unfold MomentumTorus.NN
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  push_cast
  field_simp

lemma ch_red_emb (s : TorusFourier.Tor K) (z : TorusFourier.Tor (MomentumTorus.NN r K)) :
    ch s (MomentumTorus.red r K z) = ch (MomentumTorus.emb r K s) z := by
  rw [ch_comm, ← MomentumTorus.ch_emb, ch_comm]

/-- **The transform of a periodisation.** -/
lemma hat_fibre (f : TorusFourier.Tor (MomentumTorus.NN r K) → ℂ) (s : TorusFourier.Tor K) :
    hat (fun x => ∑ z ∈ Finset.univ.filter (fun z => MomentumTorus.red r K z = x), f z) s =
      hat f (MomentumTorus.emb r K s) := by
  unfold hat
  simp only [Finset.mul_sum]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := MomentumTorus.red r K)
    (f := fun z => ch (-MomentumTorus.emb r K s) z * f z)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z hz => ?_
  rw [(Finset.mem_filter.1 hz).2.symm, ch_red_emb, emb_neg]

/-- **The kernel of the side `K` is the periodisation of that of the side `nK`.** -/
theorem kerK_periodic (r' : ℕ) (μ ν : Fin 4) (x : TorusFourier.Tor K) :
    kerK r' K μ ν x = ∑ z ∈ Finset.univ.filter (fun z => MomentumTorus.red r K z = x),
      kerK r' (MomentumTorus.NN r K) μ ν z := by
  have h := hat_injective (f := fun x => (kerK r' K μ ν x : ℂ))
    (g := fun x => ∑ z ∈ Finset.univ.filter (fun z => MomentumTorus.red r K z = x),
      (kerK r' (MomentumTorus.NN r K) μ ν z : ℂ)) (funext fun s => ?_)
  · have := congrFun h x
    exact_mod_cast this
  rw [hat_fibre, hat_kerK, hat_kerK, ← emb_neg, pk_emb, pk_emb]
  have he : MomentumTorus.emb r K s = 0 ↔ s = 0 := ⟨fun h => emb_injective r K (h.trans (emb_zero r K).symm),
    fun h => by rw [h, emb_zero]⟩
  simp only [he]

end Periodic

end RetainedSmallField
end CoreLean

end
