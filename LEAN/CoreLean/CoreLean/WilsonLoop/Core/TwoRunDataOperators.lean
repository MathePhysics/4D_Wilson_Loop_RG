module

public import CoreLean.WilsonLoop.Core.DataKernelBounds
public import CoreLean.WilsonLoop.Core.TwoRunDataGeometry
public import CoreLean.WilsonLoop.Core.TwoRunScalarGalerkin
import CoreLean.WilsonLoop.Core.DataKernelComparison

/-!
# Scalar and data operators of two local sequences

## Main statements

* `scalarGalerkinBound_iff_of_isLocalShift` transports the scalar Galerkin estimate along the
  identification of run B with the local shift of run A.
* `exists_isLocalShift_of_onLocalCubes` applies an assertion on the local cubes to the local
  sequences of two runs with their sequences of domains.
* `exists_two_run_scalar_bounds` is the scalar Galerkin estimate for the local sequences. It rests
  on the one-run estimates `exists_scalarPropagator_bounds`.
* `exists_two_run_kernel_bounds` gives the kernel bounds of the data operators from the scalar
  Galerkin estimate. It rests on `exists_hasDataKernelBounds`.
* `exists_two_run_data_bounds` combines the scalar Galerkin estimate and the
  kernel bounds with `data_defect_sum_le_sites`.

## Implementation notes

The inverse on sites is the extension of `blockInvD` by zero. We compare its entries
at the same torus points, so no choice of an inverse coordinate map is needed.

## References

* Supplement `def:two-local-sequences`, `prop:data-operators`(i), (iii).
* Core `def:walk-cubes`, `thm:walks`, [WL] `eq:shared-shells`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices WalkLocal MultiscaleAverages SequenceOperators
  SmallFieldBlocks SFBounds Real

/-- A sequence of Core `def:sequence` with its domains replaced by equal ones. The lattices of the
new sequence are definitionally those of the old one. -/
private abbrev _root_.CoreLean.Lattices.SeqDom.copy (S : SeqDom)
    (Ω : ℕ → Set (Tor (ellT S.L S.mT))) (h : S.Ω = Ω) : SeqDom :=
  { S with
    Ω := Ω
    Ω_zero := h ▸ S.Ω_zero
    Ω_succ := h ▸ S.Ω_succ
    Ω_top := h ▸ S.Ω_top
    cubes := h ▸ S.cubes
    sep := h ▸ S.sep }

section Transport

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : Scales} {d R : ℕ} [NeZero R]
  {hd : d ≤ S.mT} {D : DomainSeq S d hd R} {A : LocalSpec D.toSeqDom}
  {B : LocalSpec (D.shift S.isShift_succ).toSeqDom} (t : A.toSeqDom.IsLocalShift)
  (hB : t.fine = B.toSeqDom) {DB : Set (Site (SequenceAverages.N0 t.fine))}
  {U : Config N (SequenceAverages.N0 t.fine)} {δ β B₀ F : ℝ}

/-- Two sequences of Core `def:sequence` which agree have the same domains. -/
private theorem fine_Ω_eq {t : A.toSeqDom.IsLocalShift} (hB : t.fine = B.toSeqDom) :
    t.fine.Ω = B.toSeqDom.Ω :=
  eq_of_heq ((SeqDom.mk.injEq ..).mp hB).2.2.2.2.2

include hB

/-- The two forms of Supplement `eq:scalar-galerkin-bound` on the retained blocks: the estimate for
a local shift of run A's local sequence is the estimate for the pair of local sequences, if the
shift gives run B's. The cut on A's sites is the first domain of run B and the field of run A is
the average of `U`. -/
theorem scalarGalerkinBound_iff_of_isLocalShift :
    ScalarGalerkinBound hG A B (A.toSeqDom.ef ⁻¹' B.toSeqDom.Ω 1) DB U
      (firstAverage (fun _ ↦ True) (fun W ↦ LogM W.val) U) δ β F ↔
      t.HasRetainedScalarGalerkinBound hG U DB β δ F := by
  -- The two sequences of run B differ by their domains only: compare them at variable domains.
  have key (Ω : ℕ → Set (Tor (ellT S.L S.mT))) (hΩ : t.fine.Ω = Ω) :
      (∀ y ∈ BD A.toSeqDom (A.toSeqDom.ef ⁻¹' Ω 1), ∀ w ∈ BD (t.fine.copy Ω hΩ) DB,
        ∀ g : Form0 N (SequenceAverages.N0 (t.fine.copy Ω hΩ)),
        Function.support g ⊆
          ↑(Blk (t.fine.copy Ω hΩ).toDomSeq ((t.fine.copy Ω hΩ).toDomSeq.sc w) w) →
        ∀ x ∈ Blk A.toSeqDom.toDomSeq (A.toSeqDom.toDomSeq.sc y) y,
          ‖firstQp U (Gp (t.fine.copy Ω hΩ) hG (fun _ ↦ True) (fun W ↦ LogM W.val) U 1 DB g) x -
            Gp A.toSeqDom hG (fun _ ↦ True) (fun W ↦ LogM W.val)
              (firstAverage (fun _ ↦ True) (fun W ↦ LogM W.val) U) 1 (A.toSeqDom.ef ⁻¹' Ω 1)
              ((A.toSeqDom.ef ⁻¹' Ω 1).indicator (firstQp U g)) x‖ ≤
          F * (S.L : ℝ) ^ (-β * A.toSeqDom.toDomSeq.sc y) *
            sp S.L S.k (A.toSeqDom.toDomSeq.sc y) ^ 2 *
            exp (-(δ / 3 * A.toSeqDom.toContSeq.dd (A.toSeqDom.ef y)
              ((t.fine.copy Ω hΩ).ef w))) * ‖g‖) ↔
      t.HasRetainedScalarGalerkinBound hG U DB β δ F := by
    subst hΩ
    exact SeqDom.IsLocalShift.hasRetainedScalarGalerkinBound_iff.symm
  exact key _ (fine_Ω_eq hB)

/-- The estimate for a local shift on all determining blocks of run B gives the estimate for the
pair of local sequences (Supplement `eq:scalar-galerkin-bound`). -/
theorem scalarGalerkinBound_of_isLocalShift (h : t.HasScalarGalerkinBound hG U DB β δ F) :
    ScalarGalerkinBound hG A B (A.toSeqDom.ef ⁻¹' B.toSeqDom.Ω 1) DB U
      (firstAverage (fun _ ↦ True) (fun W ↦ LogM W.val) U) δ β F :=
  (scalarGalerkinBound_iff_of_isLocalShift t hB).mpr h.retained

omit hB in
open Classical in
/-- The kernel bounds of a local shift of run A's local sequence, with run B's domains replaced by
equal ones `Ω` (Supplement `prop:data-operators`(iii), `eq:data-identity-core`). At the domains of
run B's local sequence these are the bounds for the pair of local sequences. -/
private theorem dataKernelBounds_copy (h : t.HasDataKernelBounds hG U DB δ β B₀ F)
    (Ω : ℕ → Set (Tor (ellT S.L S.mT))) (hΩ : t.fine.Ω = Ω) :
    ∀ y ∈ BD A.toSeqDom (A.toSeqDom.ef ⁻¹' Ω 1), ∀ z ∈ BD A.toSeqDom (A.toSeqDom.ef ⁻¹' Ω 1),
    ∃ H E T Δ K C P : Tor (ellT S.L S.mT) → Tor (ellT S.L S.mT) → ℝ,
      DataShell.KernelBounds A.toSeqDom.toContSeq.dd (A.toSeqDom.dataIndex (Ω 1))
        (A.toSeqDom.dataScaleSq (Ω 1)) S.L δ β B₀ N F
        (dataSites A.toSeqDom (A.toSeqDom.ef ⁻¹' Ω 1)) (dataSites (t.fine.copy Ω hΩ) DB)
        (dataSites (t.fine.copy Ω hΩ) DB \ dataSites A.toSeqDom (A.toSeqDom.ef ⁻¹' Ω 1))
        (A.toSeqDom.ef y) (A.toSeqDom.ef z) H E T Δ K C P ∧
      ∀ u v, (t.fine.copy Ω hΩ).ef u = A.toSeqDom.ef y →
        (t.fine.copy Ω hΩ).ef v = A.toSeqDom.ef z → ∀ Z : Matrix (Fin N) (Fin N) ℂ,
        ‖blockSiteInverse hG (t.fine.copy Ω hΩ) DB U (Pi.single v Z) u -
          blockSiteInverse hG A.toSeqDom (A.toSeqDom.ef ⁻¹' Ω 1)
            (firstAverage (fun _ ↦ True) (fun W ↦ LogM W.val) U) (Pi.single z Z) y‖ ≤
        ((∑ x ∈ dataSites A.toSeqDom (A.toSeqDom.ef ⁻¹' Ω 1),
            ∑ t ∈ dataSites A.toSeqDom (A.toSeqDom.ef ⁻¹' Ω 1),
              C (A.toSeqDom.ef y) x * Δ x t * P t (A.toSeqDom.ef z)) +
          ∑ w ∈ dataSites (t.fine.copy Ω hΩ) DB \ dataSites A.toSeqDom (A.toSeqDom.ef ⁻¹' Ω 1),
            ∑ t ∈ dataSites A.toSeqDom (A.toSeqDom.ef ⁻¹' Ω 1),
              C (A.toSeqDom.ef y) w * K w t * P t (A.toSeqDom.ef z)) * ‖Z‖ := by
  subst hΩ
  exact h

end Transport

/-- An assertion on the local cubes of Supplement `def:two-local-sequences` holds for the local
sequences of a cube in the sequences of domains of `def:equal-data`. Run B's local sequence is the
local shift of run A's, and the cube is not enlarged. -/
theorem exists_isLocalShift_of_onLocalCubes {N : ℕ} {G : GaugeGroup N} {L m₀ e₀ d₀ : ℕ} {α δ : ℝ}
    {P : ∀ {T : SeqDom} (_ : ℕ) (t : T.IsLocalShift), Config N (SequenceAverages.N0 t.fine) →
      Set (Site (SequenceAverages.N0 t.fine)) → Prop}
    (h : OnLocalCubes G L m₀ e₀ d₀ α δ P) {S : Scales} (hSL : S.L = L) {d R : ℕ} [NeZero R]
    {hd : d ≤ S.mT} (D : DomainSeq S d hd R) {e m : ℕ} (hme : m + 1 ≤ e) (hed : e + 1 ≤ d)
    (hm : m₀ ≤ m) (he : e₀ ≤ e) (hdd : d₀ ≤ d) (hT : 10 * L ^ d < L ^ S.mT)
    {j : ℕ} (hj : j ≤ S.k) (hj₀ : 0 < j) (c : Tor (ellT S.L S.mT))
    (hr : (cubeSpec D.toSeqDom e m 0 hme hed j hj c).toSeqDom.toContSeq.r1 (1 / 3) (δ / 81) ≤
      (L : ℝ) ^ e)
    (hw : 2 ^ 10 * Real.log L ≤ δ * (L : ℝ) ^ e)
    (U : Config N (SequenceAverages.N0 (cubeSpec (D.shift S.isShift_succ).toSeqDom e m 0 hme hed
      (j + 1) (Nat.succ_le_succ hj) c).toSeqDom))
    (hV : SmallOn G D.toSeqDom j (tcube D.toSeqDom j c 9)
      (firstAverage (fun _ ↦ True) (fun W ↦ LogM W.val) U) α 0)
    (hU : SmallOn G (D.shift S.isShift_succ).toSeqDom (j + 1)
      (tcube (D.shift S.isShift_succ).toSeqDom (j + 1) c 9) U α 0) :
    ∃ t : (cubeSpec D.toSeqDom e m 0 hme hed j hj c).toSeqDom.IsLocalShift,
      t.fine = (cubeSpec (D.shift S.isShift_succ).toSeqDom e m 0 hme hed (j + 1)
        (Nat.succ_le_succ hj) c).toSeqDom ∧
      P 0 t U ((cubeSpec (D.shift S.isShift_succ).toSeqDom e m 0 hme hed (j + 1)
        (Nat.succ_le_succ hj) c).toSeqDom.ef ⁻¹'
          (cubeSpec (D.shift S.isShift_succ).toSeqDom e m 0 hme hed (j + 1)
            (Nat.succ_le_succ hj) c).tgt 0) := by
  subst hSL
  obtain ⟨s, -⟩ := D.exists_isLocalShift_shift
  have hLe : (S.L : ℝ) ≤ (S.L : ℝ) ^ e :=
    le_self_pow₀ (by exact_mod_cast D.toSeqDom.Lpos) (by omega)
  have htgt : (cubeSpec s.fine e m 0 hme hed (j + 1) (Nat.succ_le_succ hj) c).tgt 0 =
      (cubeSpec (D.shift S.isShift_succ).toSeqDom e m 0 hme hed (j + 1)
        (Nat.succ_le_succ hj) c).tgt 0 :=
    (LocalSpec.tgt_zero_eq_closedBall _).trans (LocalSpec.tgt_zero_eq_closedBall _).symm
  have key := h D.toSeqDom rfl s e m 0 hme hed j hj hj₀ c U hm he hdd hT (max_le hLe hr) hw hU hV
  rw [htgt] at key
  exact ⟨s.cubeShift 0 hme hed hj c hj₀, D.cubeShift_fine_eq 0 hme hed hj c s hj₀, key⟩

/-- Supplement `prop:data-operators`(i), `eq:scalar-galerkin-bound`. The smallness
and rate may be chosen below given positive caps for the one-run estimates.
It is `exists_scalarGalerkin_bound` on the cube's own local sequence, for run B's sequence of
domains as the local shift of run A's. -/
theorem exists_two_run_scalar_bounds {N : ℕ} [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L)
    {α₁ δ₁ : ℝ} (hα₁ : 0 < α₁) (hδ₁ : 0 < δ₁) :
    ∃ (m₀ e₀ d₀ R₀ : ℕ) (α δ : ℝ), α ∈ Set.Ioc (0 : ℝ) α₁ ∧ δ ∈ Set.Ioc (0 : ℝ) δ₁ ∧
    ∀ β : ℝ, 0 < β → β < 1 → ∃ F : ℝ, 0 < F ∧
    ∀ (S : Scales), S.L = L → ∀ (d R : ℕ) [NeZero R] (hd : d ≤ S.mT)
      (D : DomainSeq S d hd R) (e m : ℕ) (hme : m + 1 ≤ e) (hed : e + 1 ≤ d),
      m₀ ≤ m → e₀ ≤ e → d₀ ≤ d → R₀ ≤ R → 10 * L ^ d < L ^ S.mT →
    ∀ (j : ℕ) (hj : j ≤ S.k), 0 < j → ∀ (c : Tor (ellT S.L S.mT))
      (A : LocalSpec D.toSeqDom) (B : LocalSpec (D.shift S.isShift_succ).toSeqDom),
      A = cubeSpec D.toSeqDom e m 0 hme hed j hj c →
      B = cubeSpec (D.shift S.isShift_succ).toSeqDom e m 0 hme hed (j + 1)
        (Nat.succ_le_succ hj) c →
      A.toSeqDom.toContSeq.r1 (1 / 3) (δ / 81) ≤ (L : ℝ) ^ e →
      2 ^ 10 * Real.log L ≤ δ * (L : ℝ) ^ e →
    ∀ (DA : Set (Site (SequenceAverages.N0 A.toSeqDom)))
      (DB : Set (Site (SequenceAverages.N0 B.toSeqDom))),
      DA = A.toSeqDom.ef ⁻¹' B.toSeqDom.Ω 1 →
      DB = B.toSeqDom.ef ⁻¹' B.tgt 0 →
    ∀ (U : Config N (SequenceAverages.N0 B.toSeqDom))
      (V : Config N (SequenceAverages.N0 A.toSeqDom)),
      V = firstAverage (fun _ ↦ True) (fun W ↦ LogM W.val) U →
      SmallOn G D.toSeqDom j (tcube D.toSeqDom j c 9) V α 0 →
      SmallOn G (D.shift S.isShift_succ).toSeqDom (j + 1)
        (tcube (D.shift S.isShift_succ).toSeqDom (j + 1) c 9) U α 0 →
      ScalarGalerkinBound hG A B DA DB U V δ β F := by
  obtain ⟨m₀, e₀, d₀, α₀, δ₀, hα₀, hδ₀, hbound⟩ := exists_scalarGalerkin_bound hG L hodd hL
  refine ⟨m₀, e₀, d₀, 0, min α₁ α₀, min δ₁ δ₀, ⟨lt_min hα₁ hα₀, min_le_left _ _⟩,
    ⟨lt_min hδ₁ hδ₀.1, min_le_left _ _⟩, fun β hβ hβ' ↦ ?_⟩
  obtain ⟨F, hF, hbound⟩ := hbound β ⟨hβ, hβ'⟩ _ ⟨lt_min hδ₁ hδ₀.1, min_le_right δ₁ δ₀⟩
  refine ⟨F, hF, ?_⟩
  intro S hSL d R _ hd D e m hme hed hm he hdd _ hT j hj hj₀ c A B hA hB hr hw DA DB hDA hDB U V hV
    hVs hUs
  subst hV hDA hDB hA hB
  obtain ⟨t, ht, key⟩ := exists_isLocalShift_of_onLocalCubes
    (hbound.mono le_rfl le_rfl le_rfl (min_le_right α₁ α₀)) hSL D hme hed hm he hdd hT hj hj₀ c
    hr hw U hVs hUs
  exact scalarGalerkinBound_of_isLocalShift t ht (key rfl)

open Classical in
/-- The one-run bounds and the block identities of Supplement `prop:data-operators`(ii),
(iii), `eq:delta-k-core` and `eq:data-identity-core`, in majorant form. Given (i)
and the data splitting, the seven kernels must control the actual inverse entries
before summation. The thresholds and one-run coefficient are uniform in `β`. -/
theorem exists_two_run_kernel_bounds {N : ℕ} [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ R₀ : ℕ) (α₁ δ₁ B₀ : ℝ), 0 < α₁ ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 < B₀ ∧
    ∀ α δ β F : ℝ, α ∈ Set.Ioc (0 : ℝ) α₁ → δ ∈ Set.Ioc (0 : ℝ) δ₁ →
      0 < β → β < 1 → 0 < F →
    ∀ (S : Scales), S.L = L → ∀ (d R : ℕ) [NeZero R] (hd : d ≤ S.mT)
      (D : DomainSeq S d hd R) (e m : ℕ) (hme : m + 1 ≤ e) (hed : e + 1 ≤ d),
      m₀ ≤ m → e₀ ≤ e → d₀ ≤ d → R₀ ≤ R → 10 * L ^ d < L ^ S.mT →
    ∀ (j : ℕ) (hj : j ≤ S.k), 0 < j → ∀ (c : Tor (ellT S.L S.mT))
      (A : LocalSpec D.toSeqDom) (B : LocalSpec (D.shift S.isShift_succ).toSeqDom),
      A = cubeSpec D.toSeqDom e m 0 hme hed j hj c →
      B = cubeSpec (D.shift S.isShift_succ).toSeqDom e m 0 hme hed (j + 1)
        (Nat.succ_le_succ hj) c →
      A.toSeqDom.toContSeq.r1 (1 / 3) (δ / 81) ≤ (L : ℝ) ^ e →
      2 ^ 10 * Real.log L ≤ δ * (L : ℝ) ^ e →
    ∀ (DA : Set (Site (SequenceAverages.N0 A.toSeqDom)))
      (DB : Set (Site (SequenceAverages.N0 B.toSeqDom))),
      DA = A.toSeqDom.ef ⁻¹' B.toSeqDom.Ω 1 →
      DB = B.toSeqDom.ef ⁻¹' B.tgt 0 →
    ∀ (U : Config N (SequenceAverages.N0 B.toSeqDom))
      (V : Config N (SequenceAverages.N0 A.toSeqDom)),
      V = firstAverage (fun _ ↦ True) (fun W ↦ LogM W.val) U →
      SmallOn G D.toSeqDom j (tcube D.toSeqDom j c 9) V α 0 →
      SmallOn G (D.shift S.isShift_succ).toSeqDom (j + 1)
        (tcube (D.shift S.isShift_succ).toSeqDom (j + 1) c 9) U α 0 →
      ScalarGalerkinBound hG A B DA DB U V δ β F →
    ∀ a b : Finset (Tor (ellT S.L S.mT)), a = dataSites A.toSeqDom DA →
      b = dataSites B.toSeqDom DB → b.filter (· ∈ B.Ωl 1) = a →
    ∀ y ∈ BD A.toSeqDom DA, ∀ z ∈ BD A.toSeqDom DA,
    ∃ H E T Δ K C P : Tor (ellT S.L S.mT) → Tor (ellT S.L S.mT) → ℝ,
      DataShell.KernelBounds A.toSeqDom.toContSeq.dd (A.toSeqDom.dataIndex (B.Ωl 1))
        (A.toSeqDom.dataScaleSq (B.Ωl 1)) L δ β B₀ N F a b (b \ a)
        (A.toSeqDom.ef y) (A.toSeqDom.ef z) H E T Δ K C P ∧
      ∀ u v, B.toSeqDom.ef u = A.toSeqDom.ef y → B.toSeqDom.ef v = A.toSeqDom.ef z →
      ∀ Z : Matrix (Fin N) (Fin N) ℂ,
        ‖blockSiteInverse hG B.toSeqDom DB U (Pi.single v Z) u -
          blockSiteInverse hG A.toSeqDom DA V (Pi.single z Z) y‖ ≤
        ((∑ x ∈ a, ∑ t ∈ a, C (A.toSeqDom.ef y) x * Δ x t * P t (A.toSeqDom.ef z)) +
          ∑ w ∈ b \ a, ∑ t ∈ a, C (A.toSeqDom.ef y) w * K w t * P t (A.toSeqDom.ef z)) * ‖Z‖ := by
  obtain ⟨m₀, e₀, d₀, α₁, δ₁, B₀, hα₁, hδ₁, hB₀, hbound⟩ := exists_hasDataKernelBounds hG L hodd hL
  refine ⟨m₀, e₀, d₀, 0, α₁, δ₁, B₀, hα₁, hδ₁, hB₀, ?_⟩
  intro α δ β F hα hδ hβ hβ' hF S hSL d R _ hd D e m hme hed hm he hdd _ hT j hj hj₀ c A B hA hB
    hr hw DA DB hDA hDB U V hV hVs hUs hE a b ha hb _
  subst hV hDA hDB hA hB ha hb
  obtain ⟨t, ht, key⟩ := exists_isLocalShift_of_onLocalCubes
    ((hbound δ hδ β ⟨hβ, hβ'⟩ F hF).mono le_rfl le_rfl le_rfl hα.2) hSL D hme hed hm he hdd hT
    hj hj₀ c hr hw U hVs hUs
  subst hSL
  exact dataKernelBounds_copy t (key ((scalarGalerkinBound_iff_of_isLocalShift t ht).mp hE)) _
    (fine_Ω_eq ht)

/-- Supplement `prop:data-operators`(i), (iii), `eq:scalar-galerkin-bound` and
`eq:data-defect-core`. As in `def:two-local-sequences`, the common thresholds
and rate precede the choice of `β`. The rate is existential here, pending a link
with the one-run rate of Core `thm:small-field` and `thm:walks`.

The centre is arbitrary. A's cut is the cell union `B.Ω 1`, while B's cut is the
ball `B.tgt 0` as in `cubeDir`. Core `def:walk-cubes` uses `M₀ = L^m`,
`R₀M₀ = L^e` and `M = L^d`. The condition `m + 1 ≤ e` of `WalkLocal.cubeSpec`
excludes `R₀ = 1`. -/
theorem exists_two_run_data_bounds {N : ℕ} [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ R₀ : ℕ) (α δ : ℝ), 0 < α ∧ δ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β : ℝ, 0 < β → β < 1 → ∃ F C : ℝ, 0 < F ∧ 0 < C ∧
    ∀ (S : Scales), S.L = L → ∀ (d R : ℕ) [NeZero R] (hd : d ≤ S.mT)
      (D : DomainSeq S d hd R) (e m : ℕ) (hme : m + 1 ≤ e) (hed : e + 1 ≤ d),
      m₀ ≤ m → e₀ ≤ e → d₀ ≤ d → R₀ ≤ R → 10 * L ^ d < L ^ S.mT →
    ∀ (j : ℕ) (hj : j ≤ S.k), 0 < j → ∀ (c : Tor (ellT S.L S.mT))
      (A : LocalSpec D.toSeqDom) (B : LocalSpec (D.shift S.isShift_succ).toSeqDom),
      A = cubeSpec D.toSeqDom e m 0 hme hed j hj c →
      B = cubeSpec (D.shift S.isShift_succ).toSeqDom e m 0 hme hed (j + 1)
        (Nat.succ_le_succ hj) c →
      A.toSeqDom.toContSeq.r1 (1 / 3) (δ / 81) ≤ (L : ℝ) ^ e →
      2 ^ 10 * Real.log L ≤ δ * (L : ℝ) ^ e →
    ∀ (DA : Set (Site (SequenceAverages.N0 A.toSeqDom)))
      (DB : Set (Site (SequenceAverages.N0 B.toSeqDom))),
      DA = A.toSeqDom.ef ⁻¹' B.toSeqDom.Ω 1 →
      DB = B.toSeqDom.ef ⁻¹' B.tgt 0 →
    ∀ (U : Config N (SequenceAverages.N0 B.toSeqDom))
      (V : Config N (SequenceAverages.N0 A.toSeqDom)),
      V = firstAverage (fun _ ↦ True) (fun W ↦ LogM W.val) U →
      SmallOn G D.toSeqDom j (tcube D.toSeqDom j c 9) V α 0 →
      SmallOn G (D.shift S.isShift_succ).toSeqDom (j + 1)
        (tcube (D.shift S.isShift_succ).toSeqDom (j + 1) c 9) U α 0 →
    ∀ y ∈ BD A.toSeqDom DA,
      (∀ w ∈ BD B.toSeqDom DB, ∀ g : Form0 N (SequenceAverages.N0 B.toSeqDom),
        Function.support g ⊆ ↑(Blk B.toSeqDom.toDomSeq (B.toSeqDom.toDomSeq.sc w) w) →
        ∀ x ∈ Blk A.toSeqDom.toDomSeq (A.toSeqDom.toDomSeq.sc y) y,
          ‖firstQp U (Gp B.toSeqDom hG (fun _ ↦ True) (fun W ↦ LogM W.val) U 1 DB g) x -
            Gp A.toSeqDom hG (fun _ ↦ True) (fun W ↦ LogM W.val) V 1 DA
              (DA.indicator (firstQp U g)) x‖ ≤
          F * (L : ℝ) ^ (-β * A.toSeqDom.toDomSeq.sc y) *
            sp S.L S.k (A.toSeqDom.toDomSeq.sc y) ^ 2 *
            exp (-(δ / 3 * A.toSeqDom.toContSeq.dd (A.toSeqDom.ef y) (B.toSeqDom.ef w))) *
            ‖g‖) ∧
      ∀ z ∈ BD A.toSeqDom DA, ∀ u v, B.toSeqDom.ef u = A.toSeqDom.ef y →
        B.toSeqDom.ef v = A.toSeqDom.ef z → ∀ Z : Matrix (Fin N) (Fin N) ℂ,
          ‖blockSiteInverse hG B.toSeqDom DB U (Pi.single v Z) u -
            blockSiteInverse hG A.toSeqDom DA V (Pi.single z Z) y‖ ≤
          C * (L : ℝ) ^ (-β * (min (A.toSeqDom.toDomSeq.sc y) (A.toSeqDom.toDomSeq.sc z) : ℕ)) /
            sp S.L S.k (A.toSeqDom.toDomSeq.sc y) ^ 4 *
            exp (-(δ / 27 * A.toSeqDom.dF y z)) * ‖Z‖ := by
  classical
  obtain ⟨m₁, e₁, d₁, R₁, α₁, δ₁, B₀, hα₁, hδ₁, hB₀, hK⟩ :=
    exists_two_run_kernel_bounds G hG L hodd hL
  obtain ⟨m₂, e₂, d₂, R₂, α, δ, hα, hδ, hE⟩ :=
    exists_two_run_scalar_bounds G hG L hodd hL hα₁ hδ₁.1
  have hδ' : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans hδ₁.2⟩
  refine ⟨max m₁ m₂, max e₁ e₂, max d₁ d₂, max R₁ R₂, α, δ, hα.1, hδ', ?_⟩
  intro β hβ hβ'
  obtain ⟨F, hF, hscalar⟩ := hE β hβ hβ'
  refine ⟨F, dataDefectConstant L N δ β B₀ F, hF,
    dataDefectConstant_pos (by omega) hδ.1 hB₀ hF, ?_⟩
  intro S hSL d R _ hd D e m hme hed hm he hd' hR ht j hj hj₀ c A B hA hB hr hw
    DA DB hDA hDB U V hV hsV hsU
  subst L
  have hsc := hscalar S rfl d R hd D e m hme hed (le_of_max_le_right hm)
    (le_of_max_le_right he) (le_of_max_le_right hd') (le_of_max_le_right hR) ht j hj hj₀ c
    A B hA hB hr hw DA DB hDA hDB U V hV hsV hsU
  have hk := hK α δ β F hα hδ hβ hβ' hF S rfl d R hd D e m hme hed
    (le_of_max_le_left hm) (le_of_max_le_left he) (le_of_max_le_left hd')
    (le_of_max_le_left hR) ht j hj hj₀ c A B hA hB hr hw DA DB hDA hDB U V hV hsV hsU hsc
  intro y hy
  refine ⟨hsc y hy, ?_⟩
  intro z hz u v hu hv Z
  -- Split B’s data into the retained A sites and the extra shell.
  have hΩ (n) : B.Ωl (n + 1) = cellUnion (A.sl n) (A.tgt n) := by
    rw [hA, hB]
    exact D.cubeSpec_shift_Ω 0 hme hed hj c n
  have hΓ (n) : B.toSeqDom.Γ (n + 1) = A.toSeqDom.Γ n ∩ B.Ωl 1 := by
    rw [hA, hB]
    exact D.cubeSpec_shift_Γ 0 hme hed hj c n
  have hsub : A.Ωl 1 ⊆ B.Ωl 1 := by
    rw [A.Ωl_of_ne one_ne_zero, ← hΩ 1]
    exact B.toSeqDom.Ω_succ 1
  have hsub' : B.Ωl 1 ⊆ B.tgt 0 := by
    intro x hx
    by_contra h
    have hdist := data_separation B (by rw [hB]; exact Nat.succ_pos j)
      (cellUnion_subset _ _) x h x hx
    rw [dist_self] at hdist
    exact (mul_pos B.toSeqDom.RMS_pos (sp_pos (D.shift S.isShift_succ).toSeqDom.Lpos 0)).not_ge
      hdist.le
  have hsites : (dataSites B.toSeqDom DB).filter (· ∈ B.Ωl 1) = dataSites A.toSeqDom DA := by
    rw [hDA, hDB]
    exact dataSites_filter_eq A B hΓ hsub hsub'
  obtain ⟨H, E, T', Δ, K, C, P, bounds, hentry⟩ :=
    hk _ _ rfl rfl hsites y hy z hz
  -- Translate the width and the data points into A’s shell geometry.
  have hRM : A.toSeqDom.toContSeq.RM = (S.L : ℝ) ^ e := by
    rw [hA]
    exact cubeSpec_RM D.toSeqDom hme hed hj c
  have ha (x) (hx : x ∈ dataSites A.toSeqDom DA) :
      x ∈ A.toSeqDom.toContSeq.BF ∧ x ∈ B.Ωl 1 := by
    rw [hDA] at hx
    exact (mem_dataSites_iff (A := A.toSeqDom) hsub).mp hx
  have hb (x) (hx : x ∈ dataSites B.toSeqDom DB) :
      x ∈ T A.toSeqDom.L (A.toSeqDom.k + 1) A.toSeqDom.mT 0 := by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
    exact B.toSeqDom.ef_mem_TL0 w
  have hsep := data_separation A (by rw [hA]; exact hj₀) (hΩ 0).symm.subset
  exact (hentry u v hu hv Z).trans (mul_le_mul_of_nonneg_right
    (data_defect_sum_le_sites A.toSeqDom (B.Ωl 1) hsep hδ' hβ hβ' hB₀ hF
      (by rw [hRM]; exact hr) (by rw [hRM]; exact hw) ha hb hsites
      (Finset.mem_image_of_mem _ hy) (Finset.mem_image_of_mem _ hz) bounds) (norm_nonneg Z))

end CoreLean.WilsonLoop
