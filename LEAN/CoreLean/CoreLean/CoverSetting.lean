module

public import CoreLean.CoverPull

@[expose] public section

/-! # A covering torus

BALABAN_CORE.tex (`7b1bc7ee4571`), `lem:polarisation-covering`: "Let `𝕋'` be a torus of the side `ℓ_{𝕋'} = Nℓ_𝕋` with an
odd integer `N`, with the same spacings `a_j`, and `p : 𝕋' → 𝕋` the covering map".

The tori of the sequences have the sides `ℓ_𝕋 = 2L^{m_𝕋}` and the spacings `a_j = L^{j−k}`; a torus with the same
spacings and the side `Nℓ_𝕋` is that of a sequence `S'` with the same `L`, `k`, and `m_𝕋' = m_𝕋 + d`, `N = L^d`
(`IsCover`), and the block size of the grids is the same, `m_M' = m_M`. The covering map is the quotient map
`ℝ/ℓ'ℤ → ℝ/ℓℤ` in every coordinate (`torCov`, `torCovT`); on the points of the lattices it is the reduction of the
sites (`criticalRegularPeriodReduction`) of the periods `n ∣ n'` (`nn_dvd`), `torCovT_emb`.
* `IsCover`, `torCov`, `torCov_coe`, `torCovT`, `emb_reduce`, `torCovT_emb`, `nn_dvd`. -/

open Set

noncomputable section

namespace CoreLean
namespace Cover

open Lattices SeqDom SequenceAverages RetainedVariational MultiscaleAverages

/-- `S'` is a sequence on the torus of the side `L^dℓ_𝕋` with the spacings, the block size and `L` of `S`. -/
structure IsCover (S S' : SeqDom) (d : ℕ) : Prop where
  hL : S'.L = S.L
  hk : S'.k = S.k
  hmM : S'.mM = S.mM
  hmT : S'.mT = S.mT + d

/-- The quotient map `ℝ/p'ℤ → ℝ/pℤ` for `p' ∈ pℤ`. -/
def torCov {p p' : ℝ} (h : p' ∈ AddSubgroup.zmultiples p) : AddCircle p' →+ AddCircle p :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id ℝ) (by
    intro x hx
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨m', hm'⟩ := h
    show m • p' ∈ AddSubgroup.zmultiples p
    rw [← hm']
    exact ⟨m * m', by show (m * m') • p = m • (m' • p); rw [mul_zsmul]⟩)

lemma torCov_coe {p p' : ℝ} (h : p' ∈ AddSubgroup.zmultiples p) (r : ℝ) :
    torCov h (r : AddCircle p') = (r : AddCircle p) := rfl

/-- The covering map of the tori. -/
def torCovT {p p' : ℝ} (h : p' ∈ AddSubgroup.zmultiples p) (z : Tor p') : Tor p := fun ν => torCov h (z ν)

/-- `(v mod n)η ≡ vη` modulo `ℓ = nη`. -/
lemma emb_reduce {n : ℕ} {η ℓ : ℝ} (hℓ : ℓ = n * η) (v : ℕ) :
    (((v % n : ℕ) : ℝ) * η : AddCircle ℓ) = ((v : ℝ) * η : AddCircle ℓ) := by
  rw [QuotientAddGroup.eq]
  refine ⟨((v / n : ℕ) : ℤ), ?_⟩
  have hv : (v : ℝ) = ((v % n : ℕ) : ℝ) + n * ((v / n : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  show ((v / n : ℕ) : ℤ) • ℓ = _
  rw [zsmul_eq_mul, hℓ, hv, Int.cast_natCast]
  ring

/-- **On the points of the lattice the covering map is the reduction of the sites.** -/
lemma torCovT_emb {L k m m' n n' : ℕ} [NeZero n] [NeZero n'] (hL : 0 < L) (hn : n = 2 * L ^ (m + k))
    (hd : n ∣ n') (h : ellT L m' ∈ AddSubgroup.zmultiples (ellT L m)) (x : Blocks.Pt n') :
    torCovT h (emb L k m' x) = emb L k m (criticalRegularPeriodReduction hd x) := by
  funext ν
  show torCov h (((x ν).val : ℝ) * eta L k : AddCircle (ellT L m')) = (((ZMod.castHom hd (ZMod n) (x ν)).val : ℝ) *
    eta L k : AddCircle (ellT L m))
  rw [torCov_coe]
  have hval : (ZMod.castHom hd (ZMod n) (x ν)).val = (x ν).val % n := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [hval, emb_reduce (ellT_eq_N hL hn)]

lemma nn_dvd {h m m' k : ℕ} (hm : m ≤ m') (j : ℕ) : nn h m k j ∣ nn h m' k j :=
  critical_regular_period_dvd h hm k j

end Cover
end CoreLean

end
