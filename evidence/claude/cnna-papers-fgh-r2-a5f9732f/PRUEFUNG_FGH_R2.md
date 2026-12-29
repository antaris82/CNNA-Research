# Zweitprüfung: Papers F, G und H, Fassung R2 (Claude, 29.12.2026)

**Gegenstand.** Prüfcommit `a5f9732f06d71de07c5cc2b79b9cd3726c12cb77`, Lean-Quellstand `d78726ea42cc091791aaee126b2063b10414bc37`.

| Paper | Votum | TeX SHA-256 |
|---|---|---|
| F | **PASS**, keine Pflichtkorrektur mehr | `734b6cabc1dfe547cd95902e3bb708a9787a25ff8cd174b02554096d654ff1bc` |
| G | **PASS**, keine Pflichtkorrektur | `5dfc0bb399fec1f9eb14f4de373dc287c07106733b96a56330a16c8050c49d53` |
| H | **PASS**, keine Pflichtkorrektur | `5dee1bae7e66fb47921c3444287283a91baeea4cdfa4c430f5ee0093a3dea74d` |

**Vorher gelesen:** beide Erstgutachten (meins und Dots) und die Antworttabelle. Ein R2-Votum von Dot lag mir nicht vor. **Verfahren:** Alle Änderungen gegenüber `de54793a` einzeln gelesen und gegen Definitionen und Signaturen geprüft. Für den unveränderten Text gilt meine Erstprüfung.

**Eigene Vorarbeiten.** F: CL-70, CL-109. G: CL-21, CL-23, CL-25, CL-30, CL-88. H: CL-215 bis CL-218. Diese Beweise muss Dot abnehmen. An CL-209, CL-290, CL-293, CL-299 und CL-331 (Beweisautoren ChatGPT und Dot) habe ich nicht mitgeschrieben. Mein Votum dazu ist unabhängig, ersetzt aber keine formale Kandidatenabnahme im Katalog.

## 1. Host

- 519 Quellanker: Hash, Zeile und Name stimmen, 0 Fehler. Alle Repository-Links vorhanden, in TeX und Markdown identisch.
- **510 von 518 zitierten Deklarationen** mit `#print axioms` geprüft: 465 × `[propext, Quot.sound]`, 33 × `[Quot.sound]`, 12 × ohne Axiom. Kein `Classical.choice`, kein `sorryAx`.
- 636 noch nicht vorhandene Module neu übersetzt, Warnungen als Fehler: 636/636. `leanchecker` je Kontext: alle 27 Läufe Exit 0.
- **CL-331 ist damit technisch vollständig nachgeprüft:** alle sieben zitierten Module gebaut, im Kernel nachgespielt, 19 Deklarationen ohne Befund. Dot hat dieselben Ziele inzwischen in der historischen Importkette ebenfalls bestanden (Commit `bba033ab`). Beide Läufe sind unabhängig voneinander.
- Die elf neuen Verweise sind enthalten, ebenso H22 bis H24.
- **Importroute:** Bereits integrierte Hilfsmodule habe ich durch reine Import-Aliasse ersetzt, wenn ihr Quelltext außerhalb der Importzeilen bytegleich war. Für CL-331 kamen Hilfsquellen aus dem dort festgelegten Commit `e43c4db4`. Das ist kein PASS der ursprünglichen flachen Importkette von H22 bis H24. Deren Fehler bleibt bestehen.
- **Nicht gelaufen:** die vier Mathlib-Module mit 8 Deklarationen, der volle Lake-Build und der Gesamtbuild von MATHLIB_BRIDGE. Dafür gilt Dots Lauf.
- **Satz:** alle drei Quellen mit XeLaTeX fehlerfrei gesetzt, 11, 10 und 12 Seiten, kein überlaufender Kasten, kein fehlendes Zeichen, keine offene Referenz.
  - F `a17aea177289d165b6da982445c709dab7b41ffc8d1923914e778a7c3a07738b`
  - G `dea940755121e09f2ef76810aac799970e73fc035d06f36a5e2b1a133d92db8b`
  - H `a31acde07eecd10926552a0ebfc4b4c99fd034e1ced1be28934fd8e5a90afb5f`

## 2. Paper F

- **F14, meine frühere Pflichtkorrektur, ist richtig behoben.** Die Lean-Definition nimmt sin φ = Wurzel und quadriert das Verhältnis zweimal. Daraus folgt q²(z−1) → 4i und 7/10 zu 3/10. Numerisch bei q = 100 000: 0,700002. Die Gegenrechnung 3/4 zu 1/4 für den vollen Winkel stimmt ebenfalls.
- **F05/F06:** Der Koordinatenwechsel (x+y, y−x) ist Multiplikation mit 1−i und vertauscht mit der Drehung. 300 000 Schritte: Dosen gleich, zweites Vorzeichen umgekehrt, Zählfolgen identisch.
- **Verzögerungen:** C₁ gemessen 0,232062, Formel 0,232059. C₁ + C₂ = 3φ/π bestätigt. Der Verweis auf E §6.4 und Proposition A.2 trifft.
- **F20:** Startbedingung ergänzt, Folge an 1000 Zufallsfällen bestätigt.
- **F23/F24 (CL-331):** Ideale Tabelle und endlicher Empfänger sind getrennt. Die signierten Werte −α(1+γ²)−γ⁴ und −α−γ⁴, gleiche Gesamtenergie, gleicher Pilot und Zulauf sowie beide leeren Startbereiche entsprechen dem Code. Der Schluss gilt nur für die genannten reduzierten Daten, und der Text sagt das.
- **F28 (CL-293), F30 (CL-299):** Verschiebung und Produktformel von Hand bestätigt. Beide Aussagen sind bewusst schwach formuliert.
- **Literatur:** Gécseg/Steinby, Elser/Lan/Bendory und Bendory/Edidin/Gonzalez existieren mit den angegebenen Titeln und Autoren.

## 3. Paper G

- **G15–G17:** Der Widerspruch ist beseitigt. D1 und Kontrastsumme haben (q−1)qⁿ, das Modell aller Wörter qⁿ. Bei q = 2 fallen sie zusammen.
- **G12:** Rang-eins-Test richtig, Ergebnis −e·ω(|y⟩⟨y|). Die Unterscheidung b > 0 und b = 0 stimmt.
- **G14:** Die neue Gram-Konstruktion liefert a^|j−k| und kommt ohne Apparat aus. Das dritte, von beiden Ports verschiedene Kind ist nun Voraussetzung.
- **G17:** Das Hindernis folgt sauber: Die unitäre Bedingung erzwingt den Faktor eins, dann hätten zwei orthogonale Projektionen zusammen Gewicht zwei.
- **G19:** Beide Transportgleichungen und die Bedingung r ≥ 0 entsprechen `transport_base_iff` und `pair_transport_gap`.
- **Landsman:** Satz 3.17 ist die GNS-Konstruktion, Proposition 4.10 die Grundzustandsbedingung. Beide Nummern stimmen.

## 4. Paper H

- **H09:** Vorbereitung z+y mit Energie zwei, Ablesungen 0 und 2, Einheitskontrast −1 und +1. Der Mittelwert 1+‖w‖² beweist die Toleranz eins, erreicht bei z.
- **H12: Der Normierungsfaktor ist richtig.** `LimitSamples` quadriert ausdrücklich die halbe Diskrepanz, das Supremum ist die Energie des Zustands. Der Text beansprucht richtig nur eine kleinste obere Schranke über endliche Listen.
- **H20–H24:** Hinrichtung integriert, Umkehrung und leere Bank als Entwurf gekennzeichnet. Fester Ort und Überdeckung stehen jetzt als Voraussetzung da.
- **H25–H27 (CL-209):** Störungsschranke 4r²η², Zielschranke 8r²η²+2ε, 588/n² und die untere Schranke √2−η−d von Hand bestätigt. Rohe und transportierte Differenz sind klar getrennt.
- **H29 (CL-290):** Identität an 2000 Zufallsfällen bestätigt, `jointWidth` = (M₁+M₂)V.
- **H30:** Vertauschung und anschließender Boost ergeben die Formel. Gesamtimpuls und Einzelmassen bleiben erhalten.
- **§10:** Winkeldurchmesser 3π/n, Chebyshev-Schranke h|z|²/ε² und Fortsetzung durch die Identität sind richtig.

## 5. Empfehlungen, nicht blockierend

1. **Verweise der Serie vereinheitlichen.** F, G und H zeigen auf Paper A in `ea92ffe2`. Neuere Fassungen sind `e3b46f21` und `5f770d23`. D1 wird hier in `5f770d23` zitiert, in GF aber in `3abe8430`. Vor der Veröffentlichung für jedes Paper genau eine Fassung festlegen.
2. **Host-Abschnitt aktualisieren.** `HOST.md` nennt CL-331 noch als offen. Dots Abschluss `bba033ab` und dieser Lauf schließen das.
3. F28 und F30 nur behalten, wenn sie für den Gedankengang nötig sind. Beide sind elementar.

## 6. Grenzen

Kein Vollbuild, kein `lake check`. §10 von H und Teile von §6 in G sind gewöhnliche Analysis ohne Lean-Zertifikat, wie im Text angegeben. Keine Aussage zur Neuheit.
