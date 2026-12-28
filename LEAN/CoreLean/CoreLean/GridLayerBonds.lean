module

public import CoreLean.GridSupT
public import CoreLean.WilsonLoop.Core.SiteSets
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # The bonds of the layers under grid maps

A bond of the layers `c = (j, y, μ)` of the walk sequence whose initial site `c₋` lies in `X` has the scale `n` when `X`
lies in `Ω_{n+1}` of the new sequence, so `c₋ ∈ Ω_j` for `j ≤ n + 1`, while the walk sequence has no domain above `n`
(`lbond_scale`). `τ` keeps the lattice of the scale `n` (`GridMap.inLat_map`), and the bond `(n, τ(c₋), μ)` is a bond of
the layers of the second walk sequence (`lbMap`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump

variable {N : ℕ}

/-- **`τ` keeps the lattice of a scale `j`** whose spacing divides `L^{m_M+n+1}` and the sides of the tori. -/
lemma GridMap.inLat_map {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))} (τ : GridMap T T' n X)
    {d j : ℕ} (hd : d = T.L ^ j) (hdM : d ∣ T.L ^ (T.mM + n + 1)) (hdN : d ∣ SequenceAverages.N0 T)
    (hdN' : d ∣ SequenceAverages.N0 T') (hL : T'.L = T.L) {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X)
    (hlat : InLat T.L j x) : InLat T'.L j (τ.map x) := by
  intro ν'
  obtain ⟨ν, rfl⟩ := τ.σ.surjective ν'
  obtain ⟨r, hr⟩ := hlat ν
  have h1 := τ.val_modEq hdM hdN hdN' hx ν
  have h2 : ((x ν).val : ℤ) ≡ 0 [ZMOD d] := by
    have : ((x ν).val : ℤ) ≡ (T.L ^ j : ℕ) * r [ZMOD (SequenceAverages.N0 T)] := by
      rw [hr, ZMod.val_intCast]
      exact Int.mod_modEq _ _
    have h3 := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hdN) this
    rw [hd] at h3 ⊢
    exact h3.trans (Int.modEq_zero_iff_dvd.2 (Dvd.intro _ rfl))
  have h4 := h1.trans h2
  obtain ⟨s, hs⟩ := Int.modEq_zero_iff_dvd.1 h4
  refine ⟨s, ?_⟩
  rw [hL, ← hd]
  rw [← ZMod.natCast_zmod_val (τ.map x (τ.σ ν))]
  have : ((τ.map x (τ.σ ν)).val : ℤ) = (d : ℤ) * s := hs
  exact_mod_cast congrArg (fun t : ℤ => (t : ZMod (SequenceAverages.N0 T'))) this

namespace WGrid

variable (G : WGrid)

/-- **In the region of the step, a bond of the layers with its initial site in `X` has the scale `n`.** -/
lemma lbond_scale (hO : G.InRegion) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X) : c.1.1 = G.n := by
  obtain ⟨-, -, hΩ, hn1, -⟩ := c.property
  have hy : c.1.2.1 ∈ G.S.Ω (G.n + 1) := by
    have h := hO _ hc
    have e : G.S.ef (initialFine G.T c) = c.1.2.1 := ef_initialFine G.T c
    rwa [e] at h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · apply hn1
    have e : G.T.Ω (c.1.1 + 1) = G.S.Ω (c.1.1 + 1) := by
      show (walkSeq G.S G.n G.mw G.hmw G.hC).Ω _ = _
      rw [walkSeq_Ω, oldSeq_Ω_le G.S (by omega)]
    rw [e]
    exact G.S.Ω_anti (by omega) hy
  · have e : G.T.Ω c.1.1 = ∅ := by
      show (walkSeq G.S G.n G.mw G.hmw G.hC).Ω _ = _
      rw [walkSeq_Ω, oldSeq_Ω_gt G.S hgt]
      rfl
    rw [e] at hΩ
    rcases hΩ with h | h <;> exact absurd h (Set.notMem_empty _)

/-- **The scale of a bond of the layers is at most `n`**: the walk sequence has no domain above `n`. -/
lemma lbond_scale_le (c : LBond G.T) : c.1.1 ≤ G.n := by
  obtain ⟨-, -, hΩ, -, -⟩ := c.property
  by_contra hgt
  push Not at hgt
  have e : G.T.Ω c.1.1 = ∅ := by
    show (walkSeq G.S G.n G.mw G.hmw G.hC).Ω _ = _
    rw [walkSeq_Ω, oldSeq_Ω_gt G.S hgt]
    rfl
  rw [e] at hΩ
  rcases hΩ with h | h <;> exact absurd h (Set.notMem_empty _)

/-- The initial site of a bond of the layers lies on the lattice of its scale. -/
lemma lbond_inLat (c : LBond G.T) : InLat G.T.L c.1.1 (initialFine G.T c) :=
  initialFine_inLat G.T c

/-- The image of the initial site of a bond of the layers lies on the lattice of its scale. -/
lemma lbond_inLat' (c : LBond G.T) (hc : initialFine G.T c ∈ G.X) :
    InLat G.T'.L c.1.1 (G.τ.map (initialFine G.T c)) := by
  have hj := G.lbond_scale_le c
  refine G.τ.inLat_map rfl ?_ ?_ ?_ G.hL hc (G.lbond_inLat c)
  · exact pow_dvd_pow _ (by omega)
  · have h1 : c.1.1 ≤ G.T.k := by have := G.hjk; show c.1.1 ≤ G.S.k; omega
    rw [SequenceAverages.N0_eq]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (h1.trans (Nat.le_add_left _ _))) _
  · have h1 : c.1.1 ≤ G.T'.k := by have := G.hjk; show c.1.1 ≤ G.S'.k; rw [G.hk]; omega
    rw [SequenceAverages.N0_eq, show G.T'.L = G.T.L from G.hL]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (h1.trans (Nat.le_add_left _ _))) _

/-- **The image of a bond of the layers**: `(j, τ(c₋), σ(μ))`, `j` its scale. -/
def lbMap (c : LBond G.T) (hc : initialFine G.T c ∈ G.X) : LBond G.T' :=
  ⟨(c.1.1, G.T'.ef (G.τ.map (initialFine G.T c)), G.τ.σ c.1.2.2), G.hlb c hc⟩

/-- The initial site of the image bond is the image of the initial site. -/
lemma initialFine_lbMap (c : LBond G.T) (hc : initialFine G.T c ∈ G.X) :
    initialFine G.T' (G.lbMap c hc) = G.τ.map (initialFine G.T c) := by
  show SequenceAverages.crd G.T' 0 (G.T'.ef (G.τ.map (initialFine G.T c))) = _
  exact SequenceAverages.crd_zero_emb G.T' _

end WGrid

/-- A multiple of `m` in `ℤ/N`, `m ∣ N`, has its representative divisible by `m`. -/
lemma dvd_val_of_isMul {M m : ℕ} [NeZero M] (hm : m ∣ M) {u : ZMod M} (hu : IsMul m u) : m ∣ u.val := by
  obtain ⟨r, rfl⟩ := hu
  have h : ((((m * r : ℤ) : ZMod M).val : ℕ) : ℤ) = (m * r : ℤ) % (M : ℤ) := ZMod.val_intCast _
  have h2 : (m : ℤ) ∣ ((((m * r : ℤ) : ZMod M).val : ℕ) : ℤ) := by
    rw [h, Int.emod_def]
    exact dvd_sub (Dvd.intro r rfl) (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 hm) _)
  exact Int.natCast_dvd_natCast.1 h2

/-- **The fine site below a point of the lattice of the scale `j`**: `upN_j(crd_j y) = y`. -/
lemma upN_crd (S : SeqDom) :
    ∀ j, j ≤ S.k → ∀ x : Site (SequenceAverages.N0 S), InLat S.L j x →
      upN (SequenceAverages.hS S) S.mT S.k j (SequenceAverages.crd S j (S.ef x)) = x
  | 0, _, x, _ => SequenceAverages.crd_zero_emb S x
  | j + 1, hj, x, hx => by
    have hinj := emb_injective (N := SequenceAverages.N0 S) (L := S.L) (k := S.k) (m := S.mT) S.Lpos
      (SequenceAverages.N0_eq S)
    have hL := SequenceAverages.L_eq S
    have hxj : InLat S.L j x := fun ν => by
      obtain ⟨r, hr⟩ := hx ν
      exact ⟨S.L * r, by rw [hr]; push_cast; ring⟩
    have hup : MultiscaleAverages.up (SequenceAverages.hS S) S.mT S.k j (SequenceAverages.crd S (j + 1) (S.ef x)) =
        SequenceAverages.crd S j (S.ef x) := by
      funext ν
      simp only [MultiscaleAverages.up, SequenceAverages.crd, Lattices.SeqDom.ef,
        Function.leftInverse_invFun hinj x]
      have hdN : S.L ^ (j + 1) ∣ SequenceAverages.N0 S := by
        rw [SequenceAverages.N0_eq]
        exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
      have hdv := dvd_val_of_isMul hdN (hx ν)
      have hlt : (x ν).val / S.L ^ (j + 1) < MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k (j + 1) := by
        have h1 : (x ν).val < 2 * S.L ^ (S.mT + S.k) := (ZMod.val_lt (x ν)).trans_eq (SequenceAverages.N0_eq S)
        rw [Nat.div_lt_iff_lt_mul (pow_pos S.Lpos _)]
        unfold MultiscaleAverages.nn
        rw [← hL]
        calc (x ν).val < 2 * S.L ^ (S.mT + S.k) := h1
          _ = 2 * S.L ^ (S.mT + (S.k - (j + 1))) * S.L ^ (j + 1) := by
            rw [mul_assoc, ← pow_add]
            congr 2
            omega
      have key : S.L * ((x ν).val / S.L ^ (j + 1)) = (x ν).val / S.L ^ j := by
        obtain ⟨t, ht⟩ := hdv
        rw [ht, Nat.mul_div_cancel_left _ (pow_pos S.Lpos _), pow_succ, mul_assoc,
          Nat.mul_div_cancel_left _ (pow_pos S.Lpos _)]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ← hL, key]
    show upN (SequenceAverages.hS S) S.mT S.k j
      (MultiscaleAverages.up (SequenceAverages.hS S) S.mT S.k j (SequenceAverages.crd S (j + 1) (S.ef x))) = x
    rw [hup]
    exact upN_crd S j (by omega) x hxj

namespace WGrid

variable (G : WGrid)

/-- **The map of the bonds of the layers is injective.** -/
lemma lbMap_inj {c d : LBond G.T} (hc : initialFine G.T c ∈ G.X) (hd : initialFine G.T d ∈ G.X)
    (h : G.lbMap c hc = G.lbMap d hd) : c = d := by
  have h1 := congrArg (initialFine G.T') h
  rw [G.initialFine_lbMap, G.initialFine_lbMap] at h1
  have h2 := G.τ.injOn hc hd h1
  have hy : c.1.2.1 = d.1.2.1 := by rw [← ef_initialFine G.T c, ← ef_initialFine G.T d, h2]
  have hμ : c.1.2.2 = d.1.2.2 := G.τ.σ.injective (congrArg (fun c' : LBond G.T' => c'.1.2.2) h)
  have hj : c.1.1 = d.1.1 := congrArg (fun c' : LBond G.T' => c'.1.1) h
  exact Subtype.ext (Prod.ext hj (Prod.ext hy hμ))

open Classical in
/-- **The transport of data on the bonds of the layers**: the value of `c` at `(j, τ(c₋), σ(μ))`, `0` elsewhere. -/
def transportD (ν : LBond G.T → Matrix (Fin N) (Fin N) ℂ) : LBond G.T' → Matrix (Fin N) (Fin N) ℂ := fun c' =>
  if h : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c' then ν h.choose else 0

lemma transportD_map (ν : LBond G.T → Matrix (Fin N) (Fin N) ℂ) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X) :
    G.transportD ν (G.lbMap c hc) = ν c := by
  classical
  have h : ∃ c', ∃ hc' : initialFine G.T c' ∈ G.X, G.lbMap c' hc' = G.lbMap c hc := ⟨c, hc, rfl⟩
  unfold transportD
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg ν (G.lbMap_inj _ hc h.choose_spec.choose_spec)

lemma transportD_nmem (ν : LBond G.T → Matrix (Fin N) (Fin N) ℂ) {c' : LBond G.T'}
    (h : ¬ ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c') : G.transportD ν c' = 0 := by
  classical
  unfold transportD
  rw [dite_eq_right_of_eq_false (eq_false h)]

end WGrid

/-- **The fine radius of a box of the level `l`**: `radL_l R ≤ L^l(R + 7h + 2)` for `h ≥ 1`. -/
lemma radL_le (hh : ℕ) (hh1 : 1 ≤ hh) : ∀ l R, radL hh l R ≤ (2 * hh + 1) ^ l * (R + 7 * hh + 2)
  | 0, R => by simp only [radL, pow_zero, one_mul]; omega
  | l + 1, R => by
    show radL hh l ((2 * hh + 1) * R + 5 * hh + (2 * hh + 1) + 1) ≤ _
    refine (radL_le hh hh1 l _).trans ?_
    rw [pow_succ, mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    nlinarith

namespace WGrid

variable (G : WGrid)

/-- `L ≥ 3`, `h = (L - 1)/2 ≥ 1`. -/
lemma hS_pos : 1 ≤ SequenceAverages.hS G.T := by
  have hM := G.hM
  have hL := SequenceAverages.L_eq G.T
  by_contra h
  have h0 : SequenceAverages.hS G.T = 0 := by omega
  rw [h0] at hL
  rw [hL] at hM
  simp at hM

/-- `4L ≤ L^{m_w}`: the side of a cube of the walks against the spacing. -/
lemma four_L_le : 4 * G.S.L ≤ G.S.L ^ G.mw := by
  have hM : 12 ≤ G.S.L ^ G.mw := G.hM
  have hme := G.hme
  have heM : G.e + 1 ≤ G.mw := G.heM
  have hL3 : 3 ≤ G.S.L := by
    have := G.hS_pos
    have hL := SequenceAverages.L_eq G.T
    show 3 ≤ G.T.L
    omega
  rcases Nat.lt_or_ge G.mw 3 with h | h
  · have h2 : G.mw = 2 := by omega
    rw [h2] at hM ⊢
    have hL4 : 4 ≤ G.S.L := by
      by_contra hc
      have h3 : G.S.L = 3 := by omega
      rw [h3] at hM
      norm_num at hM
    calc 4 * G.S.L ≤ G.S.L * G.S.L := Nat.mul_le_mul_right _ hL4
      _ = G.S.L ^ 2 := (sq _).symm
  · have h9 : 9 ≤ G.S.L * G.S.L := Nat.mul_le_mul hL3 hL3
    calc 4 * G.S.L ≤ G.S.L * G.S.L * G.S.L := Nat.mul_le_mul_right _ (by omega)
      _ = G.S.L ^ 3 := by ring
      _ ≤ G.S.L ^ G.mw := Nat.pow_le_pow_right (by omega) h

/-- **The fine radius of the boxes of the levels up to `n` is at most `L^{m_w+n}`.** -/
lemma radL_le_P (l : ℕ) (hl : l ≤ G.n) :
    radL (SequenceAverages.hS G.T) l 0 ≤ G.S.L ^ (G.mw + G.n) := by
  have h1 := radL_le _ G.hS_pos l 0
  have hL := SequenceAverages.L_eq G.T
  have h4 := G.four_L_le
  have hLT : G.T.L = G.S.L := rfl
  rw [← hL, hLT] at h1
  have h7 : 0 + 7 * SequenceAverages.hS G.T + 2 ≤ 4 * G.S.L := by rw [← hLT, hL]; omega
  calc radL (SequenceAverages.hS G.T) l 0 ≤ G.S.L ^ l * (0 + 7 * SequenceAverages.hS G.T + 2) := h1
    _ ≤ G.S.L ^ G.n * (G.S.L ^ G.mw) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right G.S.Lpos hl) (h7.trans h4)
    _ = G.S.L ^ (G.mw + G.n) := by rw [pow_add, mul_comm]

end WGrid

end GridMaps
end CoreLean
