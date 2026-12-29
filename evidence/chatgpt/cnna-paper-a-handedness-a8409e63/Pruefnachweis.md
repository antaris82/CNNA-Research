# CNNA Paper A · Why?!

**Prüfnachweis vom 29. Dezember 2026**  
Jan Seeck (Herausgeber) · Bearbeitung und lokale Prüfung durch ChatGPT / Codex

Diese Ausgabe ist ein englisches Paper. Der deutsche Vergleichstext steht in der Satzzuordnung. Die Formeln (1.3) und (7.9)–(7.15) verbinden die Sektordrehung aus Satz 6 mit zwei zeitversetzten reellen Abgriffen. Das PDF enthält die neun ergänzenden Lean-Module als Dateianhänge. Alle neun sind auch unter [proof](proof/) lesbar.

## 1. Was der neue Beweis zeigt

Die Projektionen sind die Energieminimierungsprojektionen der zugelassenen Sektoren. Es gelten die Voraussetzungen von Satz 6 mit $2\le q<r$, einem nichtleeren, bei Breite $q$ zugelassenen Weg der Länge $k$ und dem Produkt $R=(2P-I)(2Q-I)$. Der Eichpunkt darf wechseln. Mit $C=[P,Q]$ und $V=\operatorname{im} C$ ist der Schritt in der Orientierung $J=\rho C$ durch

$$
\lambda=\frac{(r-q)(1-q^{-2k})}{(q+1)(r-1)},\qquad
(c,s)=\bigl(2\lambda-1,2\sqrt{\lambda(1-\lambda)}\bigr)
$$

gegeben. Die Wahl der nichtnegativen Wurzel wird in der Wegkonstruktion nachgewiesen. Für beliebige Rangdaten folgt aus der Normierung allein nur eine Aussage über das Quadrat. Deshalb gibt es neben dem allgemeinen Quadratbeweis den speziellen Satz **signed_path**.

**Modellwahl.** Der Sektorschritt wird als Phase des Paars reeller Felder verwendet. Die beiden Präparationen sind $\xi_\varepsilon=(e_1+i\varepsilon e_2)/2$. Im Code entspricht true dem positiven Vorzeichen. Der niedrigere Platz trägt die Potenz $n+1$, der folgende die Potenz $n$. Die Intensität ist die quadratische Norm von RealAnalyzer.delayed auf RealAnalyzer.window. Keiner der beiden Endwerte wird als Eingabe übergeben.

**Folgerung.** Für reelle Abgriffzeilen $u,v$ ergibt das Ausmultiplizieren der beiden Quadrate

$$
\Delta I(u,v)=I_+(u,v)-I_-(u,v)=s\det(u,v),\qquad
\Delta I(u,v)^2 I_V=-4\det(u,v)^2 C^2|_V .
$$

Für die Koordinatenzeilen ist $I_\pm=(1\pm s)/2$. Auf der Wegmode $X$ und allen ihren Vielfachen gilt zusätzlich

$$
PR^2PX-PRPRPX=-(I_+-I_-)^2 X.
$$

Die Operatorformel gilt auf $V$. Die letzte Gleichung gilt auf der Weggeraden. Diese beiden Geltungsbereiche sind verschieden. Auf einem einzelnen reellen Abgriff ist der Kontrast null. Die Vertauschung der Zeilen kehrt sein Vorzeichen um. Ohne feste Orientierung trennt die Differenz allein den Drehsinn und die Präparationshändigkeit nicht.

Für $(q,r,k)=(2,3,1)$ liefert die Phase von Paper E die beiden Werte $1/2\pm\sqrt7/8$. Das Kontrastquadrat ist $7/16$. Der Rückweg hat auf der Wegmode den Koeffizienten $1/8-9/16=-7/16$. Die Identität betrifft den gemeinsamen Skalar. Sie setzt keine Identifikation der Schirmebene mit der Bildebene des Kommutators voraus.

### Direkte Fundstellen

| Paper | Datei und Zeilen | Inhalt |
|---|---|---|
| Satz 7, (7.6) | [PaperA_Transport.lean](proof/PaperA_Transport.lean), 17–41 | Für jede zukünftige Nullrichtung eine Lorentz-Abbildung vor der Wahl des Schirmzustands. Zu jedem Zustand gibt es eine Präparation mit leeren Ausgängen, erhaltener Energie und Auslesung nach jedem Schritt. |
| Satz 8, (7.7)–(7.10) | [PaperA_Handedness.lean](proof/PaperA_Handedness.lean), 21–79 und 205–230 | Endliches Paket, beide Intensitäten, Blindheit eines Abgriffs, allgemeine Determinantenformel |
| (7.10)–(7.11) | dieselbe Datei, 85–93 und 107–192 | Sektorprodukt, Normierung, Nichtverschwinden, Bild des Kommutators, Weg und Eichpunkt, Vorzeichen |
| (7.12)–(7.13) | 232–243 und 194–203 | Beliebige reelle Zeilen und die binär-ternäre Spezialisierung |
| (6.8), (7.14) | 249–270 | Zwischenprojektion auf der Wegmode und Kontrastquadrat |
| (7.15) | 66–73 und 95–105 | Reelles Skalarprodukt, orientierte Fläche und Rekonstruktion des Winkelwertes |

Im reellen Paar aus (7.15) steht der höhere Platz zuerst. Damit gilt $4\det(a,b)=-\varepsilon\Delta I$. Die Aussage über die Rekonstruktion beider Breiten folgt durch Einsetzen von zwei so gewonnenen Winkelwerten in §6.5. Die beiden Teilbeweise sind separat formalisiert.

## 2. Kernel- und Axiomprüfung

[Quellstand a289477c3bd955d13f2642bae9fb41fff3df646c](https://github.com/antaris82/CNNA-Research/tree/a289477c3bd955d13f2642bae9fb41fff3df646c) · Lean 4.35.0 · [Werkzeugversionen](audit/versions.txt)

| Auswahl | Module | Zeilenbereiche | Deklarationen | Axiomfrei | Nur propext | Nur Quot.sound | Beide |
|---|---:|---:|---:|---:|---:|---:|---:|
| Bestand | 197 | 344 | 769 | 133 | 25 | 110 | 501 |
| Ergänzungen | 9 | 43 | 75 | 1 | 1 | 11 | 62 |
| Gesamt | 206 | 387 | 844 | 134 | 26 | 121 | 563 |

Der erste Lauf erfolgte aus einem frischen Quellverzeichnis ohne vorherige Build-Artefakte. Die 196 ausdrücklich an Lake übergebenen Ziele umfassen auch Importe der Ergänzungen. Die Menge der 197 Anker-Module ist eine andere Liste. Weitere Module werden transitiv gebaut. Lake erledigte 1.550 Aufgaben, darunter 1.549 Lean-Module. **leanchecker** prüfte alle 197 Anker-Module einzeln. Für die neun Ergänzungen wurden die Quellen mit Warnungen als Fehler kompiliert und die erzeugten Module einzeln erneut geprüft. Ein zweiter Lauf mit [replay.sh](replay.sh) verwendete den bestehenden Lake-Build, ein frisches Verzeichnis für die Ergänzungen und erneute Kernel- und Axiomprüfungen.

Die beiden Proben lesen die Deklarationsbereiche aus der Lean-Umgebung aus, verwerfen interne Details, verlangen für jeden Anker einen Treffer und sammeln die transitiven Axiome pro eindeutigem Deklarationsnamen. Ein leeres Ziel oder ein Axiom außerhalb von **propext** und **Quot.sound** bricht die Prüfung ab. Bei überlappenden Zielen nennt das Log die erste Zuordnung. Die Zahl 844 zählt weder unabhängige Theoreme noch alle Deklarationen der Abhängigkeiten. Classical.choice, sorryAx und zusätzliche Axiome kommen in diesen Profilen nicht vor. Das native Projekt hat keine externen Lake-Pakete.

- [Build](audit/lake-build.log) · [direkte Build-Ziele](audit/lake-targets.txt) · [197 Replay-Ziele](audit/modules.txt) · [Kernel-Log](audit/kernel.log) · [zweiter Lauf](audit/replay-check.log)
- [Bestandsanker](audit/native-targets.tsv) · [Lean-Probe](audit/NativeProbe.lean) · [769 Profile](audit/native.log)
- [Ergänzungsanker](audit/supplement-targets.tsv) · [Lean-Probe](audit/SupplementProbe.lean) · [75 Profile](audit/supplement.log)
- [Einzelabfragen aller 31 neuen Namen](audit/NewAxioms.lean) · [Ausgabe](audit/NewAxioms.log) · [Profilvergleich](audit/profiles.log)
- [Transport](audit/PaperA_Transport.log) · [Händigkeit](audit/PaperA_Handedness.log) · Die anderen Modulprotokolle tragen ebenfalls den jeweiligen Dateistamm.

Die vorausgehende Parallelausgabe hatte 706 Bestandsdeklarationen und 44 Ergänzungsdeklarationen. Alle 750 Namen, Anfangszeilen, Module und Axiomprofile blieben erhalten. Hinzu kommen 63 Deklarationen aus dem vorhandenen Code und 31 Deklarationen der beiden neuen Module. Die externe Begutachtung des älteren Manuskripts durch Claude und Dot erstreckt sich nicht auf diese Revision.

### Abgrenzung des Laufs

Die 344 Bereiche des nativen Bestands und die 25 übernommenen Zusatzbereiche wurden mit den verlinkten Git-Objekten abgeglichen. Die übrigen 18 Zusatzbereiche liegen in den beiden neuen Dateien. [Git-Objekte und Status](audit/git-blobs.tsv) erfasst alle 411 verschiedenen Verweise auf festgeschriebene GitHub-Dateien einschließlich ihrer Zeilenbereiche, soweit vorhanden. Der Abgleich betrifft Dateiinhalt und Zeilenexistenz. Eine Ankerprobe kann die Interpretation eines Lean-Satzes im Manuskript nicht entscheiden.

Außerhalb der Zählung wurde ein [eigener historischer Lauf](audit/historical.log) ausgeführt. Er umfasst sechs unveränderte Prüfdateien, darunter Quad.lean zu (3.2), und die dafür zusätzlich benötigte Datei LocalStar/SelectionControls.lean. Für diese Gruppe wird keine vollständige Axiomzählung beansprucht. Die klassischen mathlib-Vergleiche, der isolierte ActiveWorld-Kandidat, die historische Probe selbst und die Exportdatei gehören nicht zum aktuellen Replay. Geprüft wurde der angegebene Ausschnitt des Projekts. Das Protokoll ist keine Freigabe sämtlicher Forschungszweige.

## 3. Abgleich mit Paper E

[Paper E R2, Fassung 4cdf6e3f](https://github.com/antaris82/CNNA-Research/blob/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype/Paper_E_Prototype_R2.pdf) wurde am Original-PDF geprüft. Seine SHA-256-Prüfsumme ist e39dc3e532726aa929439ee45f35ce3f835b3e24e593b0c5412743348d5d7b62.

| Fundstelle in E | Verwendung in A | Tragweite |
|---|---|---|
| §§2.1–2.3 | §§7–8 | Zwei reelle Koordinaten einer Drehungsebene unterscheiden sich von zwei Basisvektoren eines komplexen Kanalsystems. Eine globale komplexe Struktur auf allen Sektoren wird nicht vorausgesetzt. |
| (2.2), H.6 | §§6.4, 7.4 | Die Phase $(-3/4,\sqrt7/4)$ folgt im kleinsten Fall. Das Vertauschen der Spiegelungen kehrt den Drehsinn um. BridgeAE belegt die Iteration am Startknoten als Eichpunkt. Die Verwendung im Apparat verlangt dessen eigene Modellangaben. |
| H.6 | §§7.2–7.3 | Der Nullschirm trägt die euklidische Paarung nach Vorzeichenwechsel. Der Dreierzyklus hat Ordnung drei. Die Vierteldrehung ist $(C_3-C_3^2)/\sqrt3$. Das Vertauschen zweier Kinder spiegelt die Koordinaten. |
| §§1–3, 4.2, 6.2 | Kasten nach (7.15) | Dosis, Zählmarke und beobachtete Detektorantwort sind getrennte Größen. Die zwei Intensitäten in A verwenden verschiedene Präparationen. Die beiden Armdosen in E beziehen sich auf dieselbe Eingabe. |
| §1, H.2, H.6 | §§7.3, 8.4–8.5 | Kanalindex, diskreter Schritt und Laborzeit sind verschiedene Angaben. Das Vakuumfunktional, der niedrigste Leiterzustand und das optische Vakuum des Modellvergleichs haben verschiedene Definitionen. |

Die Rechnung zeigt eine Aussage über Polarisation und Auslesung im Modell. Sie liefert keine Kalibrierung, keine Einzelklickstatistik, keine Raumzeitlokalität und keine empirische Identifikation mit einem Photon.

## 4. Gegenrechnungen, Text und Satz

- [Exakte Paketauswertung](handedness.py) und [Log](audit/handedness.log) verwenden rationale Koeffizienten von $1$ und $\sqrt{4\lambda(1-\lambda)}$. Aus den Paketen werden beide zeitversetzten Amplituden berechnet. Separat werden die beiden Projektormatrizen multipliziert. 336 Tripel, zwei Orientierungen und sechs Positionen ergeben 4.032 Prüfkonstellationen mit je beiden Präparationen. Hinzu kommen vier Achsenphasen an je sechs Positionen. Geprüft sind auch vertauschte, einzelne und kollineare Abgriffe und zwei weitere rationale Zeilenpaare mit Determinanten 7 und −1. Diese endlichen Tests ergänzen den allgemeinen Beweis.
- Die [Rechnung aus Anhang A](check_paper_a.py) und ihre erwartete Ausgabe stimmen mit dem TeX-Quelltext überein. [Log](audit/check_paper_a.log) · [Winkel und Spuren](audit/exact.log) · [Sternkoordinaten](audit/coordinates.log) · [Matrizen und Grenzfälle](audit/review_math.log).
- [Formelregister](Formelregister.tsv) ordnet 54 nummerierte Gleichungen den Seiten und Stichwörtern zu. Fünf Zeilen weisen eine Definition oder Rechenkontrolle ausdrücklich aus. Ein Link kann einen Teilschritt belegen. Die Zusammenführung im Fließtext kann zusätzliche elementare Rechnungen enthalten.
- [Satzabgleich](Satzabgleich_DE_EN.tsv) enthält 1.473 zugeordnete Einheiten einschließlich 171 Code- und Ausgabezeilen, Überschriften, Tabellen und Formeln. 384 Inhaltsblöcke sind gegen den englischen TeX-Text geprüft. Für die Textpaare stimmen die Zahlenfolgen und die Mathematik überein. Die Zuordnung ist redaktionell. Sie liefert keinen formalen Nachweis sprachlicher Äquivalenz. [Stichwörter](Anker_DE_EN.tsv) enthält 666 Zielzuordnungen. Dazu kommen 14 Rückverweise aus C.3.
- [PDF-Protokoll](audit/paper.log) und [XeLaTeX-Log](audit/xelatex.log) dokumentieren 40 A4-Seiten, 64 interne Sprünge, 616 externe Verweisvorkommen auf 434 verschiedene Ziele und die eingebetteten Dateien. Die beiden Meldungen von unicode-math betreffen die Vorrangregeln für mathematische Befehle. Es gibt keine übervollen Boxen, fehlenden Glyphen oder ungelösten Querverweise. Die Green-Identität wurde auf Seite 6 visuell kontrolliert. Webadressen der Literatur wurden hier auf Übernahme ins PDF geprüft. Es wurde keine neue Literatur- oder Neuheitsrecherche durchgeführt.

## 5. Reproduktion

Vorausgesetzt sind Bash, GNU-Coreutils, Python 3.12 oder kompatibel und Lean/Lake 4.35.0. Das Verzeichnis source enthält die 1.549 tatsächlich verwendeten Lean-Quelldateien und die drei Build-Eingaben. Sie wurden gegen die Git-Objekte des gebundenen Stands geprüft. Ein zusätzlicher Lake-Lauf mit dem gelieferten Teilauszug und den erzeugten Artefakten bestätigte die Zielauflösung. Das Archiv enthält keine kompilierten olean-Dateien.

Im entpackten Verzeichnis vor dem ersten Build ausführen

    sha256sum -c SHA256SUMS
    python3 verify.py
    bash replay.sh
    bash history.sh

Die ersten beiden Prüfungen lesen die gelieferten Dateien. Der Replay baut die benötigten Module, verwendet ein temporäres Arbeitsverzeichnis und bricht bei Fehlern ab. Alternativ akzeptieren beide Shell-Skripte den Pfad zu einem Checkout des genannten Commits. Für die rationalen Gegenrechnungen allein genügt im entpackten Verzeichnis der Aufruf

    bash numeric.sh

Für den PDF-Abgleich müssen die ausgelieferten PDF- und TeX-Dateien im selben Ordner liegen. Das folgende Beispiel nimmt den übergeordneten Ordner. Der Prüfhost verwendete PyMuPDF 1.26.6.

    python3 check_paper.py ..

Der TeX-Text ist eigenständig mit XeLaTeX zweimal übersetzbar. Für das PDF mit zusätzlich eingebetteten Lean-Dateien wird nach dem zweiten Lauf das Skript attach.py verwendet. Im folgenden Beispiel liegen die Datei CNNA_Paper_A_EN.tex und der entpackte Prüfordner nebeneinander. Das Ziel ist bewusst eine separate lokale Prüfkopie.

    xelatex -no-shell-escape -halt-on-error CNNA_Paper_A_EN.tex
    xelatex -no-shell-escape -halt-on-error CNNA_Paper_A_EN.tex
    python3 CNNA_Paper_A_EN_Pruefnachweis/attach.py CNNA_Paper_A_EN.pdf mit_belegen.pdf

Die Auslieferungsprüfsummen stehen unter [audit/paper.sha256](audit/paper.sha256). PDF-Metadaten und die Paketversionen des lokalen TeX-Systems können beim Neubau zu anderen Dateihashes führen.
