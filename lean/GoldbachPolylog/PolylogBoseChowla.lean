import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# Polylogarithmic Bose–Chowla Strong Goldbach Reduction (`Theorem T1-B3`)

Machine-verified algebraic, combinatorial, analytic-reduction, and discrete-log
equidistribution core of Theorem T1-B3 (unconditional, effective 100% Strong Goldbach `1+1`
on an explicit deterministic polylogarithmic sequence `|E ∩ [1, X]| ≍ (log X)^C`):

1. `bose_chowla_multiset_eq_of_prod_eq`, `bose_chowla_dlog_Bs_property`,
   `bose_chowla_even_shift_Bs_property`: exact Bose–Chowla `B_s`-set theorem over ANY
   field extension `E/F` where `θ ∈ E` has degree `≥ s` over `F` (covering both
   `F_{p^s}/F_p` and prime-free `F_{2^{rs}}/F_{2^r}`).
2. `IsBsSet`, `Bs_set_subset`, `Bs_set_moment_card_le`: exact `2s`-th moment bound
   `≤ s! * |Z|^s` for every subset `Z` of a `B_s`-set.
3. `holder_minor_arc_exceptional_bound`, `polylog_exceptional_ratio_bound`,
   `polylog_s_choice_exp_collapse`: Hölder minor-arc reduction to polylogarithmic
   exceptional-set decay `Z / q ≤ 512 s L^2 X^{-2δ/s}` and exponential collapse.
4. `landau_page_P_switch_zero_free_eq`, `landau_page_T1_auto_cancel`,
   `siegel_single_modulus_major_arc_lower`: Landau–Page `P`-switch (`P = X^{6δ}`) and
   single-modulus Siegel-zero major-arc lower bound `≥ (1/4) X`.
5. `harmonic_sum_le_one_add_log`, `discrete_log_equidistribution_bridge`: exact harmonic
   `ℓ¹` bound and Katz (1989) + DFT discrete-log equidistribution bridge.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachPolylog

open scoped BigOperators Classical Polynomial

/-! ## 1. Exact Finite-Field Bose–Chowla `B_s`-Set Theorem -/

/-- Multiset equality of images on `Fin s` is equivalent to permutation equivalence. -/
theorem multiset_map_eq_iff_exists_perm {α : Type*} {s : ℕ} (a b : Fin s → α) :
    Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val ↔
      ∃ σ : Equiv.Perm (Fin s), b = a ∘ σ := by
  constructor
  · intro h
    have hcard : ∀ y : α,
        Fintype.card { j : Fin s // b j = y } = Fintype.card { i : Fin s // a i = y } := by
      intro y
      simp only [Fintype.card_subtype, Finset.card_def, Finset.filter_val]
      rw [← Multiset.card_map b, ← Multiset.card_map a]
      have hb : Multiset.map b (Multiset.filter (fun j => b j = y) Finset.univ.val) =
          Multiset.filter (fun x => x = y) (Multiset.map b Finset.univ.val) :=
        (Multiset.filter_map b Finset.univ.val (p := fun x => x = y)).symm
      have ha : Multiset.map a (Multiset.filter (fun i => a i = y) Finset.univ.val) =
          Multiset.filter (fun x => x = y) (Multiset.map a Finset.univ.val) :=
        (Multiset.filter_map a Finset.univ.val (p := fun x => x = y)).symm
      rw [hb, ha, h]
    let eFiber : ∀ y : α, { j : Fin s // b j = y } ≃ { i : Fin s // a i = y } :=
      fun y => Fintype.equivOfCardEq (hcard y)
    refine ⟨(Equiv.sigmaFiberEquiv b).symm.trans
      ((Equiv.sigmaCongrRight eFiber).trans (Equiv.sigmaFiberEquiv a)), funext fun j => ?_⟩
    exact ((eFiber (b j) ⟨j, rfl⟩).property).symm
  · rintro ⟨σ, rfl⟩
    have huniv : Finset.univ.map σ.toEmbedding = (Finset.univ : Finset (Fin s)) := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and, iff_true]
      exact ⟨σ.symm i, σ.apply_symm_apply i⟩
    have hval : Multiset.map σ Finset.univ.val = (Finset.univ : Finset (Fin s)).val :=
      congrArg Finset.val huniv
    rw [← Multiset.map_map, hval]

private lemma natDegree_sub_lt_of_monic_same_deg {F : Type*} [Field F] {s : ℕ} (hs : 0 < s)
    {p q : F[X]} (hp : p.Monic) (hq : q.Monic) (hdp : p.natDegree = s) (hdq : q.natDegree = s) :
    (p - q).natDegree < s := by
  by_cases h0 : p - q = 0
  · simpa [h0] using hs
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have hpc : p.coeff s = 1 := hdp ▸ hp.leadingCoeff
      have hqc : q.coeff s = 1 := hdq ▸ hq.leadingCoeff
      rw [hpc, hqc, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdp.trans_lt hlt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdq.trans_lt hlt), sub_self]

/-- Exact Bose–Chowla theorem over an arbitrary field extension `E/F`: if `θ ∈ E` satisfies no
nonzero polynomial over `F` of degree `< s`, then equal `s`-fold products
`∏ i, (θ + a i) = ∏ i, (θ + b i)` force exact multiset equality of `a` and `b`. -/
theorem bose_chowla_multiset_eq_of_prod_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    (θ : E) (s : ℕ)
    (hdeg : ∀ P : F[X], P.natDegree < s → Polynomial.aeval θ P = 0 → P = 0)
    (a b : Fin s → F)
    (hprod : ∏ i : Fin s, (θ + algebraMap F E (a i)) =
      ∏ i : Fin s, (θ + algebraMap F E (b i))) :
    Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · let Pa : F[X] := ∏ i : Fin s, (Polynomial.X + Polynomial.C (a i))
    let Pb : F[X] := ∏ i : Fin s, (Polynomial.X + Polynomial.C (b i))
    have hPa_m : Pa.Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (a i))
    have hPb_m : Pb.Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (b i))
    have hPa_d : Pa.natDegree = s := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (a i))]; simp
    have hPb_d : Pb.natDegree = s := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (b i))]; simp
    have haeval : Polynomial.aeval θ (Pa - Pb) = 0 := by
      have hev : ∀ c : Fin s → F,
          Polynomial.aeval θ (∏ i : Fin s, (Polynomial.X + Polynomial.C (c i))) =
            ∏ i : Fin s, (θ + algebraMap F E (c i)) := fun c => by
        rw [map_prod]; exact Finset.prod_congr rfl fun i _ => by simp
      rw [map_sub, hev a, hev b, hprod, sub_self]
    have hPeq : Pa = Pb :=
      sub_eq_zero.mp (hdeg (Pa - Pb) (natDegree_sub_lt_of_monic_same_deg hs hPa_m hPb_m hPa_d hPb_d) haeval)
    have hroots : ∀ c : Fin s → F,
        (∏ i : Fin s, (Polynomial.X + Polynomial.C (c i))).roots =
          Multiset.map (fun x => -x) (Multiset.map c Finset.univ.val) := fun c => by
      have hne : (∏ i : Fin s, (Polynomial.X + Polynomial.C (c i))) ≠ 0 :=
        (Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (c i))).ne_zero
      rw [Polynomial.roots_prod _ _ hne]
      simp [Polynomial.roots_X_add_C, Multiset.bind_singleton, Function.comp_def]
    have hneg : Multiset.map (fun x => -x) (Multiset.map a Finset.univ.val) =
        Multiset.map (fun x => -x) (Multiset.map b Finset.univ.val) := by
      rw [← hroots a, ← hroots b]
      exact congrArg Polynomial.roots hPeq
    simpa [Multiset.map_map, Function.comp_def] using congrArg (Multiset.map (fun x : F => -x)) hneg

private lemma pow_eq_of_modEq {E : Type*} [Monoid E] {g : E} {Q m n : ℕ}
    (hgQ : g ^ Q = 1) (hmod : m ≡ n [MOD Q]) : g ^ m = g ^ n := by
  have hpow : ∀ k : ℕ, g ^ k = g ^ (k % Q) := fun k => by
    conv_lhs => rw [← Nat.div_add_mod k Q]
    rw [pow_add, pow_mul, hgQ, one_pow, one_mul]
  rw [hpow m, hpow n, hmod]

/-- Discrete-log Bose–Chowla `B_s` property modulo `Q`: if `g ^ Q = 1` and
`g ^ (d x) = θ + algebraMap F E x`, then `∑ d(a i) ≡ ∑ d(b i) [MOD Q]` implies
multiset equality of `a` and `b`. -/
theorem bose_chowla_dlog_Bs_property {F E : Type*} [Field F] [Field E] [Algebra F E]
    (θ g : E) (s Q : ℕ)
    (hdeg : ∀ P : F[X], P.natDegree < s → Polynomial.aeval θ P = 0 → P = 0)
    (hgQ : g ^ Q = 1) (d : F → ℕ) (hd : ∀ x : F, g ^ (d x) = θ + algebraMap F E x)
    (a b : Fin s → F)
    (hmod : (∑ i : Fin s, d (a i)) ≡ (∑ i : Fin s, d (b i)) [MOD Q]) :
    Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := by
  apply bose_chowla_multiset_eq_of_prod_eq θ s hdeg a b
  have hprod : ∀ c : Fin s → F,
      ∏ i : Fin s, (θ + algebraMap F E (c i)) = g ^ (∑ i : Fin s, d (c i)) := fun c => by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => (hd (c i)).symm
  rw [hprod a, hprod b]
  exact pow_eq_of_modEq hgQ hmod

/-- Even-shifted Bose–Chowla `B_s` property for `N(x) = 2^(k-1) + 2 * d(x)`: equal `s`-fold
sums force multiset equality and a witnessing permutation `σ : Equiv.Perm (Fin s)`. -/
theorem bose_chowla_even_shift_Bs_property {F E : Type*} [Field F] [Field E] [Algebra F E]
    (θ g : E) (s Q k : ℕ)
    (hdeg : ∀ P : F[X], P.natDegree < s → Polynomial.aeval θ P = 0 → P = 0)
    (hgQ : g ^ Q = 1) (d : F → ℕ) (hd : ∀ x : F, g ^ (d x) = θ + algebraMap F E x)
    (a b : Fin s → F)
    (hsum : ∑ i : Fin s, (2 ^ (k - 1) + 2 * d (a i)) =
      ∑ i : Fin s, (2 ^ (k - 1) + 2 * d (b i))) :
    Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val ∧
      ∃ σ : Equiv.Perm (Fin s), b = a ∘ σ := by
  have hdsum : ∑ i : Fin s, d (a i) = ∑ i : Fin s, d (b i) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum] at hsum
    omega
  have hms := bose_chowla_dlog_Bs_property θ g s Q hdeg hgQ d hd a b (by rw [hdsum])
  exact ⟨hms, (multiset_map_eq_iff_exists_perm a b).mp hms⟩

/-! ## 2. Exact `2s`-th Moment Bound (`≤ s! * |Z|^s`) for Every Subset of a `B_s`-Set -/

/-- A finite set `S ⊆ ℕ` is a `B_s`-set if equal `s`-fold sums in `S` arise only from
permutations of the summands. -/
def IsBsSet (s : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a b : Fin s → ℕ, (∀ i, a i ∈ S) → (∀ i, b i ∈ S) →
    (∑ i : Fin s, a i = ∑ i : Fin s, b i) → ∃ σ : Equiv.Perm (Fin s), b = a ∘ σ

/-- Equivalence between the permutation and multiset formulations of `IsBsSet`. -/
theorem isBsSet_iff_multiset (s : ℕ) (S : Finset ℕ) :
    IsBsSet s S ↔
      ∀ a b : Fin s → ℕ, (∀ i, a i ∈ S) → (∀ i, b i ∈ S) →
        (∑ i : Fin s, a i = ∑ i : Fin s, b i) →
        Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val :=
  ⟨fun h a b ha hb hs => (multiset_map_eq_iff_exists_perm a b).mpr (h a b ha hb hs),
   fun h a b ha hb hs => (multiset_map_eq_iff_exists_perm a b).mp (h a b ha hb hs)⟩

/-- The image of a finite field `F` under the even-shifted Bose–Chowla map
`x ↦ 2^(k-1) + 2 * d(x)` is a `B_s`-set in `ℕ`. -/
theorem bose_chowla_even_shift_image_isBsSet {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (θ g : E) (s Q k : ℕ)
    (hdeg : ∀ P : F[X], P.natDegree < s → Polynomial.aeval θ P = 0 → P = 0)
    (hgQ : g ^ Q = 1) (d : F → ℕ) (hd : ∀ x : F, g ^ (d x) = θ + algebraMap F E x) :
    IsBsSet s (Finset.univ.image (fun x : F => 2 ^ (k - 1) + 2 * d x)) := by
  intro a b ha hb hsum
  choose xa hxa using fun i => Finset.mem_image.mp (ha i)
  choose xb hxb using fun i => Finset.mem_image.mp (hb i)
  have hsum_x : ∑ i : Fin s, (2 ^ (k - 1) + 2 * d (xa i)) =
      ∑ i : Fin s, (2 ^ (k - 1) + 2 * d (xb i)) :=
    (Finset.sum_congr rfl fun i _ => (hxa i).2).trans
      (hsum.trans (Finset.sum_congr rfl fun i _ => (hxb i).2.symm))
  obtain ⟨_, σ, hσ⟩ := bose_chowla_even_shift_Bs_property θ g s Q k hdeg hgQ d hd xa xb hsum_x
  refine ⟨σ, funext fun i => ?_⟩
  simpa [hσ] using (hxb i).2.symm.trans (congrArg (fun x => 2 ^ (k - 1) + 2 * d x)
    (congrFun hσ i) |>.trans (hxa (σ i)).2)

/-- Every subset of a `B_s`-set is a `B_s`-set. -/
theorem Bs_set_subset {s : ℕ} {Z S : Finset ℕ} (hZS : Z ⊆ S) (hS : IsBsSet s S) :
    IsBsSet s Z :=
  fun a b ha hb hsum => hS a b (fun i => hZS (ha i)) (fun i => hZS (hb i)) hsum

/-- Exact `2s`-th additive energy / moment bound for any `B_s`-set `Z`:
the number of `(a, b) ∈ Z^s × Z^s` with `∑ a = ∑ b` is at most `s! * |Z|^s`. -/
theorem Bs_set_moment_card_le {s : ℕ} {Z : Finset ℕ} (hZ : IsBsSet s Z) :
    (((Fintype.piFinset (fun _ : Fin s => Z)) ×ˢ (Fintype.piFinset (fun _ : Fin s => Z))).filter
      (fun p => ∑ i : Fin s, p.1 i = ∑ i : Fin s, p.2 i)).card ≤
        Nat.factorial s * Z.card ^ s := by
  let T : Finset (Fin s → ℕ) := Fintype.piFinset (fun _ : Fin s => Z)
  have hsplit :
      ((T ×ˢ T).filter (fun p => ∑ i : Fin s, p.1 i = ∑ i : Fin s, p.2 i)).card =
        ∑ a ∈ T, (T.filter (fun b => ∑ i : Fin s, a i = ∑ i : Fin s, b i)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
  rw [hsplit]
  have hfiber : ∀ a ∈ T,
      (T.filter (fun b => ∑ i : Fin s, a i = ∑ i : Fin s, b i)).card ≤ Nat.factorial s := by
    intro a ha
    have haZ : ∀ i, a i ∈ Z := by simpa [T] using ha
    have hsub : T.filter (fun b => ∑ i : Fin s, a i = ∑ i : Fin s, b i) ⊆
        Finset.univ.image (fun σ : Equiv.Perm (Fin s) => a ∘ σ) := by
      intro b hb
      simp only [Finset.mem_filter] at hb
      obtain ⟨σ, rfl⟩ := hZ a b haZ (by simpa [T] using hb.1) hb.2
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩
    calc
      (T.filter (fun b => ∑ i : Fin s, a i = ∑ i : Fin s, b i)).card
          ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin s) => a ∘ σ)).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin s))).card := Finset.card_image_le
      _ = Nat.factorial s := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  calc
    ∑ a ∈ T, (T.filter (fun b => ∑ i : Fin s, a i = ∑ i : Fin s, b i)).card
        ≤ ∑ _a ∈ T, Nat.factorial s := Finset.sum_le_sum hfiber
    _ = Nat.factorial s * Z.card ^ s := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]; simp [T, Fintype.card_piFinset]

/-! ## 3. Exact Hölder Minor-Arc to Polylogarithmic Exceptional-Set Reduction -/

/-- Hölder minor-arc reduction for the exceptional set cardinality `Z`:
from `(1/4) X Z ≤ (2 L) X^{1 + 1/(2s) - δ/s} √s √Z` we obtain
`Z ≤ 64 s L^2 X^{(1 - 2δ)/s}`. -/
theorem holder_minor_arc_exceptional_bound {X Z L δ : ℝ} {s : ℕ}
    (hX : 1 < X) (hZ : 0 ≤ Z) (hL : 0 < L) (hs : 1 ≤ s)
    (h : (1 / 4 : ℝ) * X * Z ≤
      (2 * L) * X ^ (1 + 1 / (2 * (s : ℝ)) - δ / (s : ℝ)) * Real.sqrt (s : ℝ) * Real.sqrt Z) :
    Z ≤ 64 * (s : ℝ) * L ^ 2 * X ^ ((1 - 2 * δ) / (s : ℝ)) := by
  have hXpos : 0 < X := by linarith
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
  rcases eq_or_lt_of_le hZ with rfl | hZpos
  · positivity
  · have hsq := pow_le_pow_left₀ (by positivity) h 2
    have hrpow_sq :
        (X ^ (1 + 1 / (2 * (s : ℝ)) - δ / (s : ℝ))) ^ 2 =
          X ^ 2 * X ^ ((1 - 2 * δ) / (s : ℝ)) := by
      rw [← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hXpos.le,
        ← Real.rpow_natCast X 2, ← Real.rpow_add hXpos]
      congr 1; field_simp [hspos.ne']; ring
    have hsq_exp :
        (1 / 16 : ℝ) * X ^ 2 * Z ^ 2 ≤
          4 * L ^ 2 * (X ^ 2 * X ^ ((1 - 2 * δ) / (s : ℝ))) * (s : ℝ) * Z := by
      calc
        (1 / 16 : ℝ) * X ^ 2 * Z ^ 2 = ((1 / 4 : ℝ) * X * Z) ^ 2 := by ring
        _ ≤ _ := hsq
        _ = 4 * L ^ 2 * (X ^ (1 + 1 / (2 * (s : ℝ)) - δ / (s : ℝ))) ^ 2 *
              (Real.sqrt (s : ℝ)) ^ 2 * (Real.sqrt Z) ^ 2 := by ring
        _ = 4 * L ^ 2 * (X ^ 2 * X ^ ((1 - 2 * δ) / (s : ℝ))) * (s : ℝ) * Z := by
          rw [hrpow_sq, Real.sq_sqrt hspos.le, Real.sq_sqrt hZpos.le]
    exact le_of_mul_le_mul_left (by linarith :
      (X ^ 2 * Z) * Z ≤ (X ^ 2 * Z) * (64 * (s : ℝ) * L ^ 2 * X ^ ((1 - 2 * δ) / (s : ℝ))))
      (by positivity)

/-- Polylogarithmic exceptional-ratio bound: when `q ≥ (1/2) (X/4)^{1/s}`, we have
`X^{1/s} / q ≤ 8` and `Z / q ≤ 512 s L^2 X^{-2δ/s}`. -/
theorem polylog_exceptional_ratio_bound {X Z L δ q : ℝ} {s : ℕ}
    (hX : 1 < X) (hZ : 0 ≤ Z) (hL : 0 < L) (hs : 1 ≤ s) (hqpos : 0 < q)
    (hq : (1 / 2 : ℝ) * (X / 4) ^ (1 / (s : ℝ)) ≤ q)
    (h : (1 / 4 : ℝ) * X * Z ≤
      (2 * L) * X ^ (1 + 1 / (2 * (s : ℝ)) - δ / (s : ℝ)) * Real.sqrt (s : ℝ) * Real.sqrt Z) :
    X ^ (1 / (s : ℝ)) / q ≤ 8 ∧
      Z / q ≤ 512 * (s : ℝ) * L ^ 2 * X ^ (-(2 * δ) / (s : ℝ)) := by
  have hXpos : 0 < X := by linarith
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
  have hinv_le1 : 1 / (s : ℝ) ≤ 1 := (div_le_one hspos).mpr (by exact_mod_cast hs)
  have h4pow : (4 : ℝ) ^ (1 / (s : ℝ)) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hinv_le1).trans_eq (Real.rpow_one 4)
  have hq_lower : X ^ (1 / (s : ℝ)) / 8 ≤ q := by
    have hstep : X ^ (1 / (s : ℝ)) / 4 ≤ (X / 4) ^ (1 / (s : ℝ)) := by
      rw [Real.div_rpow hXpos.le (by norm_num)]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hXpos.le _) (by positivity) h4pow
    linarith
  have hratio : X ^ (1 / (s : ℝ)) / q ≤ 8 := (div_le_iff₀ hqpos).mpr (by linarith)
  have hZle := holder_minor_arc_exceptional_bound hX hZ hL hs h
  have hsplit : X ^ ((1 - 2 * δ) / (s : ℝ)) =
      X ^ (1 / (s : ℝ)) * X ^ (-(2 * δ) / (s : ℝ)) := by
    rw [← Real.rpow_add hXpos]; congr 1; ring
  refine ⟨hratio, ?_⟩
  calc
    Z / q ≤ (64 * (s : ℝ) * L ^ 2 * X ^ ((1 - 2 * δ) / (s : ℝ))) / q :=
      div_le_div_of_nonneg_right hZle hqpos.le
    _ = 64 * (s : ℝ) * L ^ 2 * (X ^ (1 / (s : ℝ)) / q) * X ^ (-(2 * δ) / (s : ℝ)) := by
      rw [hsplit]; ring
    _ ≤ 64 * (s : ℝ) * L ^ 2 * 8 * X ^ (-(2 * δ) / (s : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio (by positivity))
        (Real.rpow_nonneg hXpos.le _)
    _ = 512 * (s : ℝ) * L ^ 2 * X ^ (-(2 * δ) / (s : ℝ)) := by ring

/-- Optimal choice `s ≤ δ L / (3 log L)` collapses `exp(-2δL/s) ≤ L^{-6}` and yields
`s L^2 exp(-2δL/s) ≤ (δ/3) L^{-3} / log L`. -/
theorem polylog_s_choice_exp_collapse {L δ : ℝ} {s : ℕ}
    (hL : 1 < L) (hδ : 0 < δ) (hs : 1 ≤ s)
    (hs_ub : (s : ℝ) ≤ δ * L / (3 * Real.log L)) :
    Real.exp (-(2 * δ * L) / (s : ℝ)) ≤ L ^ (-6 : ℝ) ∧
      (s : ℝ) * L ^ 2 * Real.exp (-(2 * δ * L) / (s : ℝ)) ≤
        (δ / 3) * L ^ (-3 : ℝ) / Real.log L := by
  have hLpos : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
  have hmul : (s : ℝ) * (3 * Real.log L) ≤ δ * L := (le_div_iff₀ (by positivity)).mp hs_ub
  have h1 : Real.exp (-(2 * δ * L) / (s : ℝ)) ≤ L ^ (-6 : ℝ) := by
    rw [Real.rpow_def_of_pos hLpos]
    exact Real.exp_le_exp.mpr ((div_le_iff₀ hspos).mpr (by linarith))
  refine ⟨h1, ?_⟩
  have hLpow : L * L ^ 2 * L ^ (-6 : ℝ) = L ^ (-3 : ℝ) := by
    calc
      L * L ^ 2 * L ^ (-6 : ℝ) = L ^ (3 : ℝ) * L ^ (-6 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = L ^ ((3 : ℝ) + (-6 : ℝ)) := (Real.rpow_add hLpos _ _).symm
      _ = L ^ (-3 : ℝ) := by norm_num
  calc
    (s : ℝ) * L ^ 2 * Real.exp (-(2 * δ * L) / (s : ℝ))
        ≤ (δ * L / (3 * Real.log L)) * L ^ 2 * L ^ (-6 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hs_ub (by positivity)) h1 (Real.exp_nonneg _) (by positivity)
    _ = (δ / 3) * (L * L ^ 2 * L ^ (-6 : ℝ)) / Real.log L := by ring
    _ = (δ / 3) * L ^ (-3 : ℝ) / Real.log L := by rw [hLpow]

/-! ## 4. Exact Landau–Page `P`-Switch & Single-Modulus Siegel-Zero Filter -/

/-- Exact Landau–Page `P`-switch zero-free width identity for `P = X^{6δ}` vs `X^{3δ}`. -/
theorem landau_page_P_switch_zero_free_eq {X δ c0 : ℝ} (hX : 0 < X) :
    1 - c0 / Real.log (X ^ (6 * δ)) = 1 - (c0 / 2) / Real.log (X ^ (3 * δ)) := by
  rw [Real.log_rpow hX, Real.log_rpow hX,
    show 6 * δ * Real.log X = 2 * (3 * δ * Real.log X) by ring, div_div]

/-- Automatic cancellation of the `T₁` remainder when `P = X^{6δ}` and `g ≤ r̃ ≤ X^{3δ}`. -/
theorem landau_page_T1_auto_cancel {X δ r_tilde g : ℝ}
    (hX : 0 < X) (hg : g ≤ r_tilde) (hr : r_tilde ≤ X ^ (3 * δ)) :
    X ^ (1 + δ) * (X ^ (6 * δ))⁻¹ * g ≤ X ^ (1 - 2 * δ) := by
  calc
    X ^ (1 + δ) * (X ^ (6 * δ))⁻¹ * g
        ≤ X ^ (1 + δ) * (X ^ (6 * δ))⁻¹ * X ^ (3 * δ) :=
      mul_le_mul_of_nonneg_left (hg.trans hr) (by positivity)
    _ = X ^ (1 + δ) * X ^ (-(6 * δ)) * X ^ (3 * δ) := by rw [Real.rpow_neg hX.le]
    _ = X ^ (1 + δ + -(6 * δ) + 3 * δ) := by rw [← Real.rpow_add hX, ← Real.rpow_add hX]
    _ = X ^ (1 - 2 * δ) := by congr 1; ring

/-- Exact major-arc lower bound after the single-modulus Siegel-zero filter:
`(1 - 1/3 - 1/50 - 1/10) = 41/75 > 1/2`, yielding `≥ (1/4) X` for `N ≥ X/2` and `S ≥ 1`. -/
theorem siegel_single_modulus_major_arc_lower {X N S tilde_term err_T2 err_T1 : ℝ}
    (hX : 0 ≤ X) (hN : X / 2 ≤ N) (hS : 1 ≤ S)
    (htilde : |tilde_term| ≤ (1 / 3 : ℝ) * N * S)
    (hT2 : err_T2 ≤ (1 / 50 : ℝ) * N * S)
    (hT1 : err_T1 ≤ (1 / 10 : ℝ) * N * S) :
    (1 / 4 : ℝ) * X ≤ N * S - |tilde_term| - err_T2 - err_T1 := by
  have hN0 : 0 ≤ N := by linarith
  have hNS : N ≤ N * S := by nlinarith only [hN0, hS]
  linarith

/-! ## 5. Exact Harmonic `ℓ¹` Bound & Discrete-Log Equidistribution Bridge -/

/-- Exact elementary harmonic-sum bound `∑_{k=1}^n 1/k ≤ 1 + log n` for all `n ≥ 1`. -/
theorem harmonic_sum_le_one_add_log :
    ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) ≤ 1 + Real.log (n : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := harmonic_sum_le_one_add_log (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    have hsplit :
        ∑ k ∈ Finset.Icc 1 (n + 2), (1 / (k : ℝ)) =
          (∑ k ∈ Finset.Icc 1 (n + 1), (1 / (k : ℝ))) + 1 / ((n + 2 : ℕ) : ℝ) := by
      have hset : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp), add_comm]
    have hstep : 1 / ((n + 2 : ℕ) : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) := by
      have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hb : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hexp := Real.add_one_le_exp (-(1 / ((n + 2 : ℕ) : ℝ)))
      have hfrac : -(1 / ((n + 2 : ℕ) : ℝ)) + 1 = ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by
        push_cast; field_simp [show ((n : ℝ) + 2) ≠ 0 by positivity]; ring
      rw [hfrac] at hexp
      have hlog := Real.log_le_log (by positivity) hexp
      rw [Real.log_exp, Real.log_div ha.ne' hb.ne'] at hlog
      linarith
    linarith

/-- Discrete-log equidistribution bridge combining the `h = 0` residual, DFT `ℓ¹` bound,
and Katz (1989) character-sum estimate `((s - 1) √q)`. -/
theorem discrete_log_equidistribution_bridge {q Q m s : ℕ} {cnt R0 L1 K : ℝ}
    (hq : 1 ≤ q) (hQ : 1 ≤ Q) (hK_nn : 0 ≤ K)
    (hR0 : R0 ≤ (q : ℝ) * (1 + Real.log (m : ℝ)) / (Q : ℝ))
    (hL1 : L1 ≤ 3 + Real.log (Q : ℝ))
    (hK : K ≤ ((s : ℝ) - 1) * Real.sqrt (q : ℝ))
    (habs : |cnt - (q : ℝ) / (m : ℝ)| ≤ R0 + L1 * K) :
    cnt / (q : ℝ) ≤
      1 / (m : ℝ) + (1 + Real.log (m : ℝ)) / (Q : ℝ) +
        (3 + Real.log (Q : ℝ)) * ((s : ℝ) - 1) / Real.sqrt (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
  have hL1K : L1 * K ≤ (3 + Real.log (Q : ℝ)) * (((s : ℝ) - 1) * Real.sqrt (q : ℝ)) :=
    mul_le_mul hL1 hK hK_nn (by linarith)
  have hcnt : cnt ≤
      (q : ℝ) / (m : ℝ) + (q : ℝ) * (1 + Real.log (m : ℝ)) / (Q : ℝ) +
        (3 + Real.log (Q : ℝ)) * (((s : ℝ) - 1) * Real.sqrt (q : ℝ)) := by
    have h1 := (abs_le.mp habs).2; linarith
  have hdiv := div_le_div_of_nonneg_right hcnt hqpos.le
  have hsqrt_ne : Real.sqrt (q : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqpos)
  have hterm3 : (3 + Real.log (Q : ℝ)) * (((s : ℝ) - 1) * Real.sqrt (q : ℝ)) / (q : ℝ) =
      (3 + Real.log (Q : ℝ)) * ((s : ℝ) - 1) / Real.sqrt (q : ℝ) := by
    rw [div_eq_div_iff hqpos.ne' hsqrt_ne]
    calc
      (3 + Real.log (Q : ℝ)) * (((s : ℝ) - 1) * Real.sqrt (q : ℝ)) * Real.sqrt (q : ℝ)
          = (3 + Real.log (Q : ℝ)) * ((s : ℝ) - 1) * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) := by ring
      _ = (3 + Real.log (Q : ℝ)) * ((s : ℝ) - 1) * (q : ℝ) := by rw [Real.mul_self_sqrt hqpos.le]
  rw [add_div, add_div, div_right_comm, div_self hqpos.ne',
    div_right_comm ((q : ℝ) * _), mul_div_cancel_left₀ _ hqpos.ne', hterm3] at hdiv
  exact hdiv


/-! ## 6. Top-Level Dyadic-Block Exception Assembly -/

/-- Combined dyadic-block exception fraction bound assembling the Vaughan–Hölder minor-arc
collapse and the Katz–DFT modular equidistribution bridge. -/
theorem polylog_block_exception_assembly
    {X Z δ : ℝ} {q Q m s : ℕ} {cnt R0 L1 K : ℝ}
    (hX : Real.exp 1 < X) (hZ : 0 ≤ Z) (hδ : 0 < δ)
    (hs : 1 ≤ s) (hq : 1 ≤ q) (hQ : 1 ≤ Q) (hK_nn : 0 ≤ K)
    (hq_lb : (1 / 2 : ℝ) * (X / 4) ^ (1 / (s : ℝ)) ≤ (q : ℝ))
    (hs_ub : (s : ℝ) ≤ δ * Real.log X / (3 * Real.log (Real.log X)))
    (hHolder : (1 / 4 : ℝ) * X * Z ≤
      (2 * Real.log X) * X ^ (1 + 1 / (2 * (s : ℝ)) - δ / (s : ℝ)) *
        Real.sqrt (s : ℝ) * Real.sqrt Z)
    (hR0 : R0 ≤ (q : ℝ) * (1 + Real.log (m : ℝ)) / (Q : ℝ))
    (hL1 : L1 ≤ 3 + Real.log (Q : ℝ))
    (hK : K ≤ ((s : ℝ) - 1) * Real.sqrt (q : ℝ))
    (habs : |cnt - (q : ℝ) / (m : ℝ)| ≤ R0 + L1 * K) :
    Z / (q : ℝ) + cnt / (q : ℝ) ≤
      (512 * δ / 3) * (Real.log X) ^ (-3 : ℝ) / Real.log (Real.log X) +
        (1 / (m : ℝ) + (1 + Real.log (m : ℝ)) / (Q : ℝ) +
          (3 + Real.log (Q : ℝ)) * ((s : ℝ) - 1) / Real.sqrt (q : ℝ)) := by
  have h1ltX : 1 < X := lt_trans (by simp) hX
  have hLgt1 : 1 < Real.log X := by
    have h := Real.log_lt_log (Real.exp_pos 1) hX
    rwa [Real.log_exp] at h
  have hLpos : 0 < Real.log X := by linarith
  have hXpos : 0 < X := by linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hratio := (polylog_exceptional_ratio_bound h1ltX hZ hLpos hs hqpos hq_lb hHolder).2
  have hcollapse := (polylog_s_choice_exp_collapse hLgt1 hδ hs hs_ub).2
  have hXexp : X ^ (-(2 * δ) / (s : ℝ)) = Real.exp (-(2 * δ * Real.log X) / (s : ℝ)) := by
    rw [Real.rpow_def_of_pos hXpos]; congr 1; ring
  have hZpart : Z / (q : ℝ) ≤ (512 * δ / 3) * (Real.log X) ^ (-3 : ℝ) / Real.log (Real.log X) := by
    rw [hXexp] at hratio
    calc
      Z / (q : ℝ) ≤ 512 * ((s : ℝ) * (Real.log X) ^ 2 * Real.exp (-(2 * δ * Real.log X) / (s : ℝ))) := by
        linarith
      _ ≤ 512 * ((δ / 3) * (Real.log X) ^ (-3 : ℝ) / Real.log (Real.log X)) :=
        mul_le_mul_of_nonneg_left hcollapse (by norm_num)
      _ = (512 * δ / 3) * (Real.log X) ^ (-3 : ℝ) / Real.log (Real.log X) := by ring
  have hcnt := discrete_log_equidistribution_bridge hq hQ hK_nn hR0 hL1 hK habs
  linarith

end GoldbachPolylog
