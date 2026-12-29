# Unabhängige Prüfung: Papers GF-R und GF-B (Claude, 29.12.2026)

**Gegenstand.** Prüfcommit `af81267abcaec8ee69b5367248f5e36a91e79716` (Verzeichnis `evidence/chatgpt/cnna-papers-gf-529867eb`), Quellstand `529867eb90b86d138fa521cac4fa9cb3beb2542d`.

| | PDF SHA-256 | TeX SHA-256 |
|---|---|---|
| GF-R (13 S.) | `4068afaf5631ce96a6000246d947dc4e149e1cfc8dc94d1ec221fcf598b020f1` | `0723c9e91286a49f95e756a38a43bf01e9df6765f7d6ec4ff24a4611a272fa8b` |
| GF-B (14 S.) | `61b3eece0cf7d698d4f5f35d69f565088dda1b6d28911eb7eb901205de01e32f` | `e31fd7750807663f2230642a8d2363e8d0474323ae1343f47ca73f3983f72cf2` |

**Votum GF-R: mathematisch PASS.** Kein falscher Satz gefunden.
**Votum GF-B: mathematisch PASS.** Kein falscher Satz gefunden. Die mit D markierten Teile (überwiegend §§8–14) beruhen auf einem offenen Kandidaten und sind damit kein integrierter Bestand.

**Offenlegung.** Eine Prüfung von Dot zu GF lag mir nicht vor. CL-110 bis CL-114 habe ich selbst integriert, CL-104 und CL-109 enthalten eigene Beweise. Für GF1–GF5 (GF-R §§3–4, GF-B §§2, 3, 5, 7) sowie B20/B21 und die von CL-104 abhängigen Teile von GF-R §8 ist mein Votum deshalb Text-, Rechen- und Kernelprüfung. Die unabhängige Beweisabnahme dieser Stellen liegt bei Dot.

## 1. Host

- SHA256SUMS des Pakets vollständig in Ordnung. Keines der mitgelieferten Skripte ausgeführt.
- 71 integrierte Module: Quelltexte bytegleich mit `529867eb`. 31 zitierte Kandidatenmodule samt Importhülle (59 Dateien) neu aus den Originalquellen übersetzt, Warnungen als Fehler: 59/59.
- `#print axioms` für alle 516 zitierten Deklarationen: 470 × `[propext, Quot.sound]`, 37 × `[Quot.sound]`, 3 × `[propext]`, 6 × ohne Axiom. Kein `Classical.choice`, kein `sorryAx`.
- `leanchecker` über 71 + 59 Module: PASS.
- **Die offene Lücke des Autors ist auf meinem Host geschlossen.** `Phase3_0214.CL111Comparison` und `Phase3_0139.DiagonalReadout`, die dort nur als Ersatzfassung liefen, sind hier in der Originalfassung übersetzt und mit `GenesisMassTransport`, `CL114Ritz` und `CL114Filter` nochmals getrennt durch `leanchecker` gelaufen: PASS. Die Bestandsobjekte stammen aus meinem inkrementellen Bestand, nicht aus einem frischen Vollbau.
- Interne Links: GF-R 59, GF-B 64 verschiedene Ziele, alle vorhanden.

## 2. GF-R: Antworten auf die Prüffragen

1. **R01–R04.** Quantoren stimmen: nichtleere Liste, gemeinsame Karte. Beispiel 1/2 → 2, Differenz 3/2 nachgerechnet.
2. **R05–R15.** Hebelgrenze z ≥ z² und Rang-eins-Inverse an 500 Zufallsbäumen ohne Verstoß, unsichtbare Kante eingeschlossen. z = 1 bei beiden gelisteten Endpunkten: 400/400. Der Ausschluss r = 0, z = 1 ist nötig und steht im Text.
3. **R16–R23.** Vorzeichen und Faktor 4 bzw. 1/4 von Hand bestätigt. Die Tabelle in §5 folgt aus cos 120°, cos 240°, cos 360°. Die Formel für zwei Löser stimmt algebraisch.
4. **R24–R26.** Schranke cℓ ≥ k²bE(x) in 20 000 Zufallsfällen ohne Verstoß, Gleichheit durch die angegebene Konstruktion erreicht. Das Beispiel 225/64 mit (−3/2, 9/8) ist exakt. c = 0 ist korrekt nur aus der Erreichbarkeit ausgenommen.
5. **R29–R41.** Der leere Slot (R29) und der vorbereitete Zulauf (R40) sind verschiedene Voraussetzungen und werden getrennt. Die Kostenformel stimmt mit der Lean-Definition überein, u und v sind dort Summe und Differenz. Beide Gram-Matrizen in §10 stimmen: Abstand 2 → 6. Beim Eingang (1,1) folgt Last 2 und Koeffizient −3/5.
6. **R44–R54.** Das Liftargument trägt, weil die Zuwächse gegen null gehen und die Radien fest sind. Die Blockkonstruktion habe ich für w_j = j+1 über drei Blöcke gerechnet: Viertelumlauf je Block, Ausgang 1, 0, 1, Kosten 0,57 ≤ M = 1. Das Bandbeispiel trennt gleiche Quadrate und verschiedene Grenzwerte wie behauptet.

## 3. GF-B: Antworten auf die Prüffragen

1. **B02–B12.** Tangente, Grad fünf und 4dG³t(1−t²)² bestätigt. **Der Faktor zwei ist richtig gesetzt:** V′ = S(D/2, Δ, w), aber ẇ = W(D, 2Δ, w), stationärer Punkt 3/4 statt 5/8. Geschlossene Lösung numerisch bestätigt. Ensemblewerte 0 und −D/8 exakt. a′ = 56/65, b′ = 33/65 exakt.
2. **B13–B15.** c = 0, Wiederholungen und Determinante 1 − c² stimmen.
3. **B23–B26.** Turn = −Ritz-Residuum auf dem Einheitskreis. Ratenabfall c²a²b²(1−r²) bestätigt.
4. **B27–B39.** Vier verschiedene Herkünfte von 1/q sind sauber getrennt. Die Dunkelheit im Text (MX = MUX = MVX = 0) ist wörtlich die Lean-Definition. „Aktiv“ und „beobachtbar“ stimmen ebenfalls. In B39 hängt der Zustand von Länge und Buchstabe ab, wie der Text sagt.
5. **B52–B55.** Die Paarungstabelle erzwingt fünf unabhängige Richtungen. Es ist eine Untergrenze, keine Dimension. B55 schließt nur dieses konkrete Paar als quaternionische Einheiten aus.
6. **B40–B56 und §12.** Alle 216 Zuordnungen durchgerechnet: Anzahlen 36/108/72, Spuren −3/8, −1/8, 0, Block −H/8. Die Altersschwelle c⁶/2 ist die Lean-Definition.

Zu §§9–11 habe ich Aussagen, Definitionen und Lineare Algebra geprüft und den Kernel laufen lassen. Ein unabhängiges endliches Zahlenmodell der verbundenen Schritte U, V habe ich nicht gebaut.

## 4. Vor Veröffentlichung zu ändern

**Beide**
1. **Projekteigene Begriffe ohne Definition.** Ein Außenstehender kann diese Stellen nicht nachvollziehen: „protected rounds“ und „admissible level“ (beide Papers), „protected apparatus“, „six-arm construction“, „native rotor“ mit α, β und R ohne Formel, „clean, empty-slot, positive-stock histories“ und „weak rule“ (GF-R), „designated protected feeder“, „joined parent and child“, „joined star“, „lost packet“ und „reverse-read witness“ (GF-B). Je ein Satz oder eine kleine Begriffstabelle reicht.
2. **Etablierte Herkunft nennen.** Bisher ist nur Lüders zitiert. Es fehlen:
   - Rang-eins-Inverse: Sherman, Morrison, 1950, DOI 10.1214/aoms/1177729893
   - Vierpunktbedingung: Buneman, 1974, DOI 10.1016/0095-8956(74)90047-1
   - Gedächtnisterm nach Projektion: Mori, 1965, DOI 10.1143/PTP.33.423
   - Kern c^d auf Bäumen: Haagerup, 1978, DOI 10.1007/BF01410082. Er gibt auch den passenden positiven Bereich.
   - Nichtlineare Drift und gleiche Dichte: Gisin, 1990, DOI 10.1016/0375-9601(90)90786-N

   Bibliographische Daten bei Crossref abgeglichen, die Arbeiten selbst für dieses Gutachten nicht gelesen. Die Zuordnung bitte am Original prüfen.
3. **Verweise nachziehen.** Paper A existiert in zwei parallelen Fassungen (`5f770d23` und `e3b46f21`). F, G und H liegen inzwischen als R2 unter `a5f9732f` vor, GF-B zeigt noch auf `de54793a`.

**GF-B**
4. **Offener Kandidat.** Rund die Hälfte des Papers hängt an `CR-chatgpt-0b25114c`. Vor einer Veröffentlichung entweder den Kandidaten regulär prüfen und integrieren oder diese Abschnitte sichtbar als vorläufig führen. Die kleine Hochstellung D genügt dafür nicht.
5. **Mehrfach belegte Buchstaben.** V ist Vektor (§2), Funktional (§3) und Schritt (§9). T ist Drehung, dritte Potenz und Matrixprodukt. R ist Energie, Residuum, verlorenes Paket und Lesung. Entweder umbenennen oder je Abschnitt neu erklären.

## 5. Empfehlungen

- GF-R §8: α, β und den Überlebensfaktor R einmal als Zahlen oder Formel angeben.
- GF-R §12: Schon in der Überschrift „analytisch, nicht in Lean“ sagen. Der Kasten tut es, die Einordnung ist richtig.
- Seitenumbruch vor jedem Abschnitt lässt viele Seiten zu einem Drittel leer. Ohne ihn werden beide Papers merklich kürzer.

## 6. Grenzen

Kein Vollbau, kein `lake check`, kein MATHLIB_BRIDGE-Lauf. §12 von GF-R und die Ensemble- und Flussdeutung in GF-B sind gewöhnliche Analysis und nicht Lean-geprüft. Keine Aussage zur Neuheit.
